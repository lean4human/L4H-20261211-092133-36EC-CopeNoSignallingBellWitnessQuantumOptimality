import Basics

open scoped BigOperators

noncomputable section

lemma ite_finset_sum {I : Type*} (S : Finset I) (f : I → ℝ) (c : Prop) [Decidable c] :
    (if c then ∑ i ∈ S, f i else 0) = ∑ i ∈ S, if c then f i else 0 := by
  by_cases h : c <;> simp [h]

lemma local_of_distribution {I : Type*} [Fintype I] (r : I → Resp) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    copeIsLocal (fun x y a b => ∑ i, if (r i).1 x=a ∧ (r i).2 y=b then w i else 0) := by
  classical
  let W : Resp → ℝ := fun q => ∑ i, if r i=q then w i else 0
  refine ⟨W, fun q => Finset.sum_nonneg (fun i _ => by split <;> simp [hw]), ?_, ?_⟩
  · unfold W
    rw [Finset.sum_comm]
    simpa [Finset.sum_ite_eq'] using hs
  · intro x y a b
    unfold W
    simp_rw [ite_finset_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (r i)]
    · simp
    · intro q _ hq; simp [Ne.symm hq]
    · simp

lemma local_convex {I : Type*} [Fintype I] (q : I → Loss) (w : I → ℝ)
    (hq : ∀ i, copeIsLocal (q i)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) :
    copeIsLocal (fun x y a b => ∑ i, w i*q i x y a b) := by
  classical
  choose W hW hsum hqeq using hq
  refine ⟨fun r => ∑ i, w i * W i r,
    fun r => Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hW i r)), ?_, ?_⟩
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum, mul_one]
    exact hs
  · intro x y a b
    simp_rw [hqeq, Finset.mul_sum, ite_finset_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    split <;> simp

def marginalA (p : Bin) (x : Fin 2) (a : Bool) : ℝ := ∑ b : Bool, p x 0 a b

def marginalB (p : Bin) (y : Fin 2) (b : Bool) : ℝ := ∑ a : Bool, p 0 y a b

def joint (p : Bin) (x : Fin 2) (a b0 b1 : Bool) : ℝ :=
    p x 0 a b0 * p x 1 a b1 / marginalA p x a

lemma joint_nonneg (p : Bin) (hp : copeIsNoSignalling p) (x : Fin 2) (a b0 b1 : Bool) :
    0 ≤ joint p x a b0 b1 := by
  unfold joint marginalA
  exact div_nonneg (mul_nonneg (hp.1 _ _ _ _) (hp.1 _ _ _ _))
    (Finset.sum_nonneg fun _ _ => hp.1 _ _ _ _)

lemma left_marginal (p : Bin) (hp : copeIsNoSignalling p) (x : Fin 2) (a : Bool) (y : Fin 2) :
    ∑ b : Bool, p x y a b = marginalA p x a := hp.2.2.1 x y 0 a

lemma right_marginal (p : Bin) (hp : copeIsNoSignalling p) (x y : Fin 2) (b : Bool) :
    ∑ a : Bool, p x y a b = marginalB p y b := hp.2.2.2 x 0 y b

lemma joint_sum_right (p : Bin) (hp : copeIsNoSignalling p) (x : Fin 2) (a b0 : Bool) :
    ∑ b1 : Bool, joint p x a b0 b1 = p x 0 a b0 := by
  unfold joint
  rw [← Finset.sum_div, ← Finset.mul_sum, left_marginal p hp]
  by_cases h : marginalA p x a=0
  · have hb : p x 0 a b0=0 := by
      have hle := Finset.single_le_sum (f := fun b => p x 0 a b) (fun b _ => hp.1 x 0 a b) (Finset.mem_univ b0)
      change p x 0 a b0 ≤ marginalA p x a at hle
      rw [h] at hle
      exact le_antisymm hle (hp.1 _ _ _ _)
    simp [h,hb]
  · exact mul_div_cancel_right₀ _ h

lemma joint_sum_left (p : Bin) (hp : copeIsNoSignalling p) (x : Fin 2) (a b1 : Bool) :
    ∑ b0 : Bool, joint p x a b0 b1 = p x 1 a b1 := by
  unfold joint
  rw [← Finset.sum_div, ← Finset.sum_mul, left_marginal p hp]
  by_cases h : marginalA p x a=0
  · have hb : p x 1 a b1=0 := by
      have hle := Finset.single_le_sum (f := fun b => p x 1 a b) (fun b _ => hp.1 x 1 a b) (Finset.mem_univ b1)
      rw [left_marginal p hp,h] at hle
      exact le_antisymm hle (hp.1 _ _ _ _)
    simp [h,hb]
  · exact mul_div_cancel_left₀ _ h

lemma joint_total (p : Bin) (hp : copeIsNoSignalling p) (x : Fin 2) :
    ∑ a : Bool, ∑ b0 : Bool, ∑ b1 : Bool, joint p x a b0 b1 = 1 := by
  simp_rw [joint_sum_right p hp]
  exact hp.2.1 x 0

abbrev LeftSample := Fin 2 × Bool × Bool × Bool

def leftWeight (p : Bin) (i : LeftSample) : ℝ := joint p i.1 i.2.1 i.2.2.1 i.2.2.2 / 2

def leftResp (keep : Fin 2 → Fin 2 → Bool) (i : LeftSample) : Resp :=
  (fun x => if keep i.1 x then some i.2.1 else none,
   fun y => some (if y=0 then i.2.2.1 else i.2.2.2))

def leftBox (p : Bin) (keep : Fin 2 → Fin 2 → Bool) : Loss :=
  fun x y a b => ∑ i : LeftSample, if (leftResp keep i).1 x=a ∧ (leftResp keep i).2 y=b then leftWeight p i else 0

lemma leftWeight_total (p : Bin) (hp : copeIsNoSignalling p) : ∑ i : LeftSample, leftWeight p i=1 := by
  unfold leftWeight
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_div, joint_total p hp]
  norm_num [Fin.sum_univ_two]

lemma leftBox_local (p : Bin) (hp : copeIsNoSignalling p) (keep : Fin 2 → Fin 2 → Bool) : copeIsLocal (leftBox p keep) :=
  local_of_distribution (leftResp keep) (leftWeight p)
    (fun i => div_nonneg (joint_nonneg p hp _ _ _ _) (by norm_num)) (leftWeight_total p hp)

lemma joint_selected (p : Bin) (hp : copeIsNoSignalling p) (g y : Fin 2) (detect : Bool) (a b : Option Bool) :
    (∑ a₀ : Bool, ∑ b₀ : Bool, ∑ b₁ : Bool,
      if (if detect then some a₀ else none)=a ∧ some (if y=0 then b₀ else b₁)=b
      then joint p g a₀ b₀ b₁ / 2 else 0) =
    match b with
    | none => 0
    | some b => if detect then (match a with | none => 0 | some a => p g y a b / 2)
      else if a=none then marginalB p y b / 2 else 0 := by
  have hr (a₀ b₀ : Bool) := joint_sum_right p hp g a₀ b₀
  have hl (a₀ b₁ : Bool) := joint_sum_left p hp g a₀ b₁
  have hm (b : Bool) := right_marginal p hp g y b
  have hrff := hr false false
  have hrft := hr false true
  have hrtf := hr true false
  have hrtt := hr true true
  have hlff := hl false false
  have hlft := hl false true
  have hltf := hl true false
  have hltt := hl true true
  have hmf := hm false
  have hmt := hm true
  cases detect <;> rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> fin_cases y <;>
    simp at * <;> linarith only [hrff,hrft,hrtf,hrtt,hlff,hlft,hltf,hltt,hmf,hmt]

lemma leftBox_formula (p : Bin) (hp : copeIsNoSignalling p) (keep : Fin 2 → Fin 2 → Bool) (x y : Fin 2) (a b : Option Bool) :
    leftBox p keep x y a b = ∑ g : Fin 2,
      match b with
      | none => 0
      | some b => if keep g x then (match a with | none => 0 | some a => p g y a b / 2)
        else if a=none then marginalB p y b / 2 else 0 := by
  unfold leftBox
  simp only [Fintype.sum_prod_type, leftResp, leftWeight]
  apply Finset.sum_congr rfl
  intro g _
  exact joint_selected p hp g y (keep g x) a b

lemma guess_formula (p : Bin) (hp : copeIsNoSignalling p) (x y : Fin 2) (a b : Option Bool) :
    leftBox p (fun g x => decide (g=x)) x y a b =
      match a,b with
      | some a,some b => p x y a b/2
      | none,some b => marginalB p y b/2
      | _,_ => 0 := by
  rw [leftBox_formula p hp]
  fin_cases x <;> cases a <;> cases b <;> simp [Fin.sum_univ_two]

lemma onlyBob_formula (p : Bin) (hp : copeIsNoSignalling p) (x y : Fin 2) (a b : Option Bool) :
    leftBox p (fun _ _ => false) x y a b =
      match a,b with
      | none,some b => marginalB p y b
      | _,_ => 0 := by
  rw [leftBox_formula p hp]
  cases a <;> cases b <;> simp [Fin.sum_univ_two] <;> ring

def swapBinary (p : Bin) : Bin := fun x y a b => p y x b a
def swapLoss (q : Loss) : Loss := fun x y a b => q y x b a

lemma swap_ns (p : Bin) (hp : copeIsNoSignalling p) : copeIsNoSignalling (swapBinary p) := by
  refine ⟨fun x y a b => hp.1 y x b a, ?_, ?_, ?_⟩
  · intro x y
    unfold swapBinary
    rw [Finset.sum_comm]
    exact hp.2.1 y x
  · intro x y z a
    exact hp.2.2.2 y z x a
  · intro x z y b
    exact hp.2.2.1 y x z b

lemma swap_local (q : Loss) (hq : copeIsLocal q) : copeIsLocal (swapLoss q) := by
  obtain ⟨w,hw,hs,he⟩ := hq
  let r : Resp → Resp := fun r => (r.2,r.1)
  have h := local_of_distribution r w hw hs
  convert h using 1
  funext x y a b
  simp [swapLoss,he,r,and_comm]

lemma swap_marginal (p : Bin) (x : Fin 2) (a : Bool) : marginalB (swapBinary p) x a = marginalA p x a := rfl

def noClicks : Loss := detBox (fun _ => none,fun _ => none)
lemma noClicks_local : copeIsLocal noClicks := by
  have h := local_of_distribution (fun _ : Unit => ((fun _ => none,fun _ => none) : Resp)) (fun _ => (1:ℝ))
    (fun _ => by norm_num) (by simp)
  convert h using 1
  funext x y a b
  simp [noClicks,detBox]

def components (p : Bin) : Fin 5 → Loss :=
  ![leftBox p (fun g x => decide (g=x)),
    swapLoss (leftBox (swapBinary p) (fun g x => decide (g=x))),
    leftBox p (fun _ _ => false),
    swapLoss (leftBox (swapBinary p) (fun _ _ => false)),noClicks]

def weights (eta : ℝ) : Fin 5 → ℝ :=
  ![eta^2,eta^2,eta*(1-eta)-eta^2/2,eta*(1-eta)-eta^2/2,(1-eta)^2]

lemma small_efficiency_local (p : Bin) (hp : copeIsNoSignalling p) (eta : ℝ) (h0 : 0≤eta) (h2 : eta≤2/3) :
    copeIsLocal (copeApplyLoss eta p) := by
  have hsp := swap_ns p hp
  have hcomp : ∀ i, copeIsLocal (components p i) := by
    intro i
    fin_cases i
    · exact leftBox_local p hp _
    · exact swap_local _ (leftBox_local _ hsp _)
    · exact leftBox_local p hp _
    · exact swap_local _ (leftBox_local _ hsp _)
    · exact noClicks_local
  have hweight : ∀ i, 0≤weights eta i := by
    have hmul : 0≤eta*(1-3*eta/2) := mul_nonneg h0 (by linarith)
    intro i
    fin_cases i <;> simp [weights] <;> nlinarith
  have hsum : ∑ i, weights eta i=1 := by
    simp [Fin.sum_univ_succ,weights]
    ring
  have h := local_convex (components p) (weights eta) hcomp hweight hsum
  convert h using 1
  funext x y a b
  simp only [components,weights,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,
    swapLoss]
  rw [guess_formula p hp, guess_formula _ hsp, onlyBob_formula p hp, onlyBob_formula _ hsp]
  cases a <;> cases b <;> simp [noClicks,detBox,copeApplyLoss,swapBinary,swap_marginal] <;>
    try rw [left_marginal p hp, right_marginal p hp]
  all_goals try rw [left_marginal p hp]
  all_goals try rw [right_marginal p hp]
  all_goals ring_nf
  case none.some b =>
    have hm := right_marginal p hp x y b
    simp at hm
    linear_combination (eta-eta^2)*hm
  case some.none a =>
    have hm := left_marginal p hp x a y
    simp at hm
    linear_combination (eta-eta^2)*hm
