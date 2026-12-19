import Target

open scoped BigOperators

noncomputable section

abbrev Bin := CopeBinaryBox 2 2
abbrev Loss := CopeLossBox 2 2
abbrev Resp := CopeLocalResponse 2 2

def sign (b : Bool) : ℝ := if b then -1 else 1
def csign (x y : Fin 2) : ℝ := if x=1 ∧ y=1 then -1 else 1

def mapped (f : Bool) (a : Option Bool) : Bool := a.getD f

def chsh (f : Bool) : Loss := fun x y a b => csign x y * sign (mapped f a) * sign (mapped f b)

def averaged : Loss := fun x y a b => (chsh false x y a b + chsh true x y a b)/2

def detBox (r : Resp) : Loss := fun x y a b => if r.1 x=a ∧ r.2 y=b then 1 else 0

lemma det_value (s : Loss) (r : Resp) : copeBellValue s (detBox r) =
    ∑ x : Fin 2, ∑ y : Fin 2, s x y (r.1 x) (r.2 y) := by
  unfold copeBellValue
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (r.1 x)]
  · rw [Finset.sum_eq_single (r.2 y)]
    · simp [detBox]
    · intro b _ hb; simp [detBox,hb.symm]
    · simp
  · intro a _ ha; simp [detBox,ha.symm]
  · simp

lemma chsh_det (f : Bool) (r : Resp) : copeBellValue (chsh f) (detBox r) ≤ 2 := by
  rw [det_value, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  unfold chsh csign sign
  norm_num
  split <;> split <;> split <;> split <;> norm_num

lemma averaged_det (r : Resp) : copeBellValue averaged (detBox r) ≤ 2 := by
  have h : copeBellValue averaged (detBox r) =
      (copeBellValue (chsh false) (detBox r) + copeBellValue (chsh true) (detBox r))/2 := by
    unfold copeBellValue averaged
    simp_rw [add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [h]
  linarith [chsh_det false r, chsh_det true r]

lemma bell_local_bound (s : Loss) (k : ℝ) (hdet : ∀ r, copeBellValue s (detBox r) ≤ k)
    (q : Loss) (hq : copeIsLocal q) : copeBellValue s q ≤ k := by
  obtain ⟨w,hw,hs,he⟩ := hq
  have h : copeBellValue s q = ∑ r, w r * copeBellValue s (detBox r) := by
    unfold copeBellValue detBox
    simp_rw [he, Finset.mul_sum]
    simp_rw [Finset.sum_comm (t := (Finset.univ : Finset Resp))]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split <;> ring
  rw [h]
  calc
    _ ≤ ∑ r, w r * k := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hdet r) (hw r)
    _ = k := by rw [← Finset.sum_mul,hs,one_mul]
