import Target
import QuantumBound
import Witness

theorem wishpool_disproof : ¬wishpool_target_prop := by
  intro h
  have hvalid : ∀ q : Loss, copeIsLocal q → copeBellValue averaged q ≤ 2 :=
    bell_local_bound averaged 2 averaged_det
  have hns : ∃ p : Bin, copeIsExtremeNoSignalling p ∧ ∀ eta ∈ Set.Icc (0:ℝ) 1,
      copeCriticalEfficiency (mA:=2) (mB:=2) copeIsNoSignalling < eta →
      2 < copeBellValue averaged (copeApplyLoss eta p) := by
    refine ⟨prBox,pr_extreme,?_⟩
    intro eta _ he
    exact pr_violates eta (ns_critical_lower.trans_lt he)
  obtain ⟨p,hp,hviolate⟩ := h 2 2 (by norm_num) (by norm_num) averaged 2 hvalid hns
    (4/5) (by norm_num) (quantum_critical_upper.trans_lt (by norm_num))
  rw [averaged_loss] at hviolate
  have hu := quantum_corr_upper p hp
  nlinarith
