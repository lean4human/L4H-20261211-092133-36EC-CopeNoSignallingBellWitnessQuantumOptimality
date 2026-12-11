import Mathlib

open scoped BigOperators

abbrev CopeBinaryBox (mA mB : ℕ) := Fin mA → Fin mB → Bool → Bool → ℝ
abbrev CopeLossBox (mA mB : ℕ) := Fin mA → Fin mB → Option Bool → Option Bool → ℝ
abbrev CopeLocalResponse (mA mB : ℕ) :=
  (Fin mA → Option Bool) × (Fin mB → Option Bool)

def copeIsNoSignalling {mA mB : ℕ} (p : CopeBinaryBox mA mB) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧
  (∀ x y, (∑ a : Bool, ∑ b : Bool, p x y a b) = 1) ∧
  (∀ x y z a, (∑ b : Bool, p x y a b) = ∑ b : Bool, p x z a b) ∧
  (∀ x z y b, (∑ a : Bool, p x y a b) = ∑ a : Bool, p z y a b)

def copeIsExtremeNoSignalling {mA mB : ℕ} (p : CopeBinaryBox mA mB) : Prop :=
  copeIsNoSignalling p ∧
  ∀ (q r : CopeBinaryBox mA mB) (t : ℝ), copeIsNoSignalling q →
    copeIsNoSignalling r → 0 < t → t < 1 →
    (∀ x y a b, p x y a b = t * q x y a b + (1 - t) * r x y a b) →
    q = p ∧ r = p

-- Local factors represent binary POVM effects by adjoint times factor.
def copeIsQuantum {mA mB : ℕ} (p : CopeBinaryBox mA mB) : Prop :=
  ∃ (dA dB : ℕ) (state : Fin dA → Fin dB → ℂ)
    (alice : Fin mA → Bool → Fin dA → Fin dA → ℂ)
    (bob : Fin mB → Bool → Fin dB → Fin dB → ℂ),
    (∑ i : Fin dA, ∑ j : Fin dB, Complex.normSq (state i j)) = 1 ∧
    (∀ x i u,
      (∑ a : Bool, ∑ j : Fin dA, star (alice x a j i) * alice x a j u) =
        (if i = u then 1 else 0)) ∧
    (∀ y j v,
      (∑ b : Bool, ∑ i : Fin dB, star (bob y b i j) * bob y b i v) =
        (if j = v then 1 else 0)) ∧
    ∀ x y a b, p x y a b =
      ∑ i : Fin dA, ∑ j : Fin dB, Complex.normSq
        (∑ u : Fin dA, ∑ v : Fin dB, alice x a i u * bob y b j v * state u v)

noncomputable def copeApplyLoss {mA mB : ℕ} (eta : ℝ) (p : CopeBinaryBox mA mB) :
    CopeLossBox mA mB :=
  fun x y a b =>
    match a, b with
    | some a, some b => eta ^ 2 * p x y a b
    | none, some b => eta * (1 - eta) * (∑ a : Bool, p x y a b)
    | some a, none => eta * (1 - eta) * (∑ b : Bool, p x y a b)
    | none, none => (1 - eta) ^ 2

def copeIsLocal {mA mB : ℕ} (q : CopeLossBox mA mB) : Prop :=
  ∃ w : CopeLocalResponse mA mB → ℝ,
    (∀ r, 0 ≤ w r) ∧ (∑ r : CopeLocalResponse mA mB, w r) = 1 ∧
    ∀ x y a b, q x y a b =
      ∑ r : CopeLocalResponse mA mB, if r.1 x = a ∧ r.2 y = b then w r else 0

noncomputable def copeBellValue {mA mB : ℕ} (s q : CopeLossBox mA mB) : ℝ :=
  ∑ x : Fin mA, ∑ y : Fin mB, ∑ a : Option Bool, ∑ b : Option Bool,
    s x y a b * q x y a b

noncomputable def copeCriticalEfficiency {mA mB : ℕ}
    (admissible : CopeBinaryBox mA mB → Prop) : ℝ :=
  sInf {eta : ℝ | eta ∈ Set.Icc 0 1 ∧
    ∃ p : CopeBinaryBox mA mB, admissible p ∧ ¬ copeIsLocal (copeApplyLoss eta p)}

def wishpool_target_prop : Prop :=
  ∀ (mA mB : ℕ), 2 ≤ mA → 2 ≤ mB →
    ∀ (s : CopeLossBox mA mB) (k : ℝ),
      (∀ q : CopeLossBox mA mB, copeIsLocal q → copeBellValue s q ≤ k) →
      (∃ p : CopeBinaryBox mA mB, copeIsExtremeNoSignalling p ∧
        ∀ eta ∈ Set.Icc (0 : ℝ) 1,
          copeCriticalEfficiency (mA := mA) (mB := mB) copeIsNoSignalling < eta →
          k < copeBellValue s (copeApplyLoss eta p)) →
      ∀ eta ∈ Set.Icc (0 : ℝ) 1,
        copeCriticalEfficiency (mA := mA) (mB := mB) copeIsQuantum < eta →
        ∃ p : CopeBinaryBox mA mB, copeIsQuantum p ∧ k < copeBellValue s (copeApplyLoss eta p)
