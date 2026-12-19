import PRBox

open Matrix
open scoped BigOperators

noncomputable section

def CH : Loss := fun x y a b =>
  (if a=some true ∧ b=some true then csign x y else 0) -
  (if x=0 ∧ y=0 ∧ a=some true then 1 else 0) -
  (if x=0 ∧ y=0 ∧ b=some true then 1 else 0)

lemma CH_det (r : Resp) : copeBellValue CH (detBox r) ≤ 0 := by
  rw [det_value, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two,CH,csign]
  norm_num
  by_cases h1 : r.1 0=some true <;> by_cases h2 : r.1 1=some true <;>
    by_cases h3 : r.2 0=some true <;> by_cases h4 : r.2 1=some true <;> simp [h1,h2,h3,h4]

lemma CH_loss (eta : ℝ) (p : Bin) : copeBellValue CH (copeApplyLoss eta p)=
    eta^2*(p 0 0 true true+p 0 1 true true+p 1 0 true true-p 1 1 true true)-
      eta*((∑ b : Bool, p 0 0 true b)+(∑ a : Bool, p 0 0 a true)) := by
  norm_num [copeBellValue,CH,csign,copeApplyLoss,Fin.sum_univ_two,Fintype.sum_option]
  ring

def rawState (i j : Fin 2) : ℂ := if i=j then if i=0 then 9 else 1 else 0

def scale : ℝ := 1/Real.sqrt 82

def psi (i j : Fin 2) : ℂ := (scale:ℂ)*rawState i j

def projA (x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x=0 then !![0,0;0,1] else !![1/10,3/10;3/10,9/10]

def projB (y : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if y=0 then !![0,0;0,1] else !![1/10,-3/10;-3/10,9/10]

def facA (x : Fin 2) (a : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if a then projA x else 1-projA x

def facB (y : Fin 2) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if b then projB y else 1-projB y

lemma scale_sq : scale^2=1/82 := by
  unfold scale
  rw [div_pow,Real.sq_sqrt (by norm_num : 0≤(82:ℝ))]
  norm_num

lemma normSq_scale : Complex.normSq (scale:ℂ)=1/82 := by
  rw [Complex.normSq_ofReal,← pow_two,scale_sq]

def rawAmp (x y : Fin 2) (a b : Bool) (i j : Fin 2) : ℂ :=
  ∑ u : Fin 2, ∑ v : Fin 2, facA x a i u * facB y b j v * rawState u v

def witnessBox : Bin := fun x y a b => (∑ i : Fin 2, ∑ j : Fin 2,
    Complex.normSq (rawAmp x y a b i j))/82

lemma witness_quantum : copeIsQuantum witnessBox := by
  refine ⟨2,2,psi,fun x a => facA x a, fun y b => facB y b,?_,?_,?_,?_⟩
  · simp only [psi,Complex.normSq_mul,normSq_scale,Fin.sum_univ_two]
    norm_num [rawState,Complex.normSq_apply]
  · intro x i u
    fin_cases x <;> fin_cases i <;> fin_cases u <;>
      norm_num [facA,projA,Fin.sum_univ_two,Matrix.one_apply,Matrix.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_succ,map_ofNat]
  · intro y j v
    fin_cases y <;> fin_cases j <;> fin_cases v <;>
      norm_num [facB,projB,Fin.sum_univ_two,Matrix.one_apply,Matrix.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_succ,map_ofNat]
  · intro x y a b
    unfold witnessBox
    have he (i j : Fin 2) :
        (∑ u : Fin 2, ∑ v : Fin 2, facA x a i u*facB y b j v*psi u v) = (scale:ℂ)*rawAmp x y a b i j := by
      unfold rawAmp psi
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    simp_rw [he,Complex.normSq_mul,normSq_scale]
    simp_rw [← Finset.mul_sum]
    ring

lemma CH_witness : 0<copeBellValue CH (copeApplyLoss (3/4) witnessBox) := by
  rw [CH_loss]
  norm_num [witnessBox,rawAmp,rawState,facA,facB,projA,projB,Fin.sum_univ_two,
    Matrix.one_apply,Matrix.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_succ,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

lemma quantum_critical_upper : copeCriticalEfficiency (mA:=2) (mB:=2) copeIsQuantum ≤ 3/4 := by
  unfold copeCriticalEfficiency
  apply csInf_le
  · exact ⟨0, fun x hx => hx.1.1⟩
  · refine ⟨by norm_num,witnessBox,witness_quantum,?_⟩
    intro h
    exact (not_lt_of_ge (bell_local_bound CH 0 CH_det _ h)) CH_witness
