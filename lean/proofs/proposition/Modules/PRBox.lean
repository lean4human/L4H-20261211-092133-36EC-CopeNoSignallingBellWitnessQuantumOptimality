import LocalModel

open scoped BigOperators

noncomputable section

def prBox : Bin := fun x y a b => if (a != b) = decide (x=1 ∧ y=1) then 1/2 else 0

lemma pr_ns : copeIsNoSignalling prBox := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y a b; fin_cases x <;> fin_cases y <;> cases a <;> cases b <;> norm_num [prBox]
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [prBox]
  · intro x y z a; fin_cases x <;> fin_cases y <;> fin_cases z <;> cases a <;> norm_num [prBox]
  · intro x z y b; fin_cases x <;> fin_cases z <;> fin_cases y <;> cases b <;> norm_num [prBox]

lemma pr_unique (p : Bin) (hp : copeIsNoSignalling p)
    (hz : ∀ x y a b, prBox x y a b=0 → p x y a b=0) : p=prBox := by
  have hsum00 := hp.2.1 0 0
  have hsum01 := hp.2.1 0 1
  have hsum10 := hp.2.1 1 0
  have hsum11 := hp.2.1 1 1
  have ha0f := hp.2.2.1 0 0 1 false
  have ha0t := hp.2.2.1 0 0 1 true
  have ha1f := hp.2.2.1 1 0 1 false
  have ha1t := hp.2.2.1 1 0 1 true
  have hb0f := hp.2.2.2 0 1 0 false
  have hb0t := hp.2.2.2 0 1 0 true
  have hb1f := hp.2.2.2 0 1 1 false
  have hb1t := hp.2.2.2 0 1 1 true
  have hz0001 := hz 0 0 false true (by norm_num [prBox])
  have hz0010 := hz 0 0 true false (by norm_num [prBox])
  have hz0101 := hz 0 1 false true (by norm_num [prBox])
  have hz0110 := hz 0 1 true false (by norm_num [prBox])
  have hz1001 := hz 1 0 false true (by norm_num [prBox])
  have hz1010 := hz 1 0 true false (by norm_num [prBox])
  have hz1100 := hz 1 1 false false (by norm_num [prBox])
  have hz1111 := hz 1 1 true true (by norm_num [prBox])
  funext x y a b
  fin_cases x <;> fin_cases y <;> cases a <;> cases b <;> norm_num [prBox] at * <;> linarith

lemma pr_extreme : copeIsExtremeNoSignalling prBox := by
  refine ⟨pr_ns,?_⟩
  intro q r t hq hr ht0 ht1 he
  have z (x y : Fin 2) (a b : Bool) (hz : prBox x y a b=0) : q x y a b=0 ∧ r x y a b=0 := by
    have hnq := mul_nonneg ht0.le (hq.1 x y a b)
    have hnr := mul_nonneg (by linarith : 0≤1-t) (hr.1 x y a b)
    have h := he x y a b
    rw [hz] at h
    have h1 : t*q x y a b=0 := by linarith
    have h2 : (1-t)*r x y a b=0 := by linarith
    exact ⟨(mul_eq_zero.mp h1).resolve_left ht0.ne', (mul_eq_zero.mp h2).resolve_left (by linarith)⟩
  exact ⟨pr_unique q hq (fun x y a b hz => (z x y a b hz).1),
    pr_unique r hr (fun x y a b hz => (z x y a b hz).2)⟩

def corrValue (p : Bin) : ℝ := ∑ x : Fin 2, ∑ y : Fin 2, ∑ a : Bool, ∑ b : Bool,
  csign x y * sign a * sign b * p x y a b

lemma averaged_loss (eta : ℝ) (p : Bin) :
    copeBellValue averaged (copeApplyLoss eta p) = eta^2*corrValue p + 2*(1-eta)^2 := by
  norm_num [copeBellValue,averaged,chsh,mapped,csign,sign,copeApplyLoss,corrValue,Fin.sum_univ_two,Fintype.sum_option]
  ring

lemma pr_corr : corrValue prBox = 4 := by norm_num [corrValue,prBox,csign,sign,Fin.sum_univ_two]

lemma pr_violates (eta : ℝ) (h : 2/3<eta) : 2<copeBellValue averaged (copeApplyLoss eta prBox) := by
  rw [averaged_loss,pr_corr]
  nlinarith [mul_pos (show 0<eta by linarith) (show 0<eta-2/3 by linarith)]

lemma pr_nonlocal : ¬copeIsLocal (copeApplyLoss 1 prBox) := by
  intro h
  have hu := bell_local_bound averaged 2 averaged_det _ h
  exact (not_lt_of_ge hu) (pr_violates 1 (by norm_num))

lemma ns_critical_lower : 2/3 ≤ copeCriticalEfficiency (mA:=2) (mB:=2) copeIsNoSignalling := by
  unfold copeCriticalEfficiency
  apply le_csInf
  · exact ⟨1, by norm_num, prBox,pr_ns,pr_nonlocal⟩
  · rintro eta ⟨heta,p,hp,hn⟩
    by_contra h
    exact hn (small_efficiency_local p hp eta heta.1 (by linarith))
