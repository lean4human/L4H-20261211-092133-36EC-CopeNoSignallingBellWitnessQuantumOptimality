import PRBox

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

noncomputable section

def sqn {n : Type*} [Fintype n] (v : n → ℂ) : ℝ := (star v ⬝ᵥ v).re

def pairing {n : Type*} [Fintype n] (u v : n → ℂ) : ℝ := (star u ⬝ᵥ v).re

lemma sqn_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ sqn v :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (R:=ℂ) v)).1

lemma sqn_mulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    sqn (A *ᵥ v) = pairing v ((Aᴴ*A) *ᵥ v) := by
  unfold sqn pairing
  rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,← dotProduct_mulVec]

lemma pair_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ} (h : A.PosSemidef) (v : n → ℂ) :
    0≤pairing v (A *ᵥ v) := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1

lemma contraction {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (ha : (Aᴴ=A)) (hpos : (1-A*A).PosSemidef) (v : n → ℂ) : sqn (A *ᵥ v) ≤ sqn v := by
  rw [sqn_mulVec,ha]
  have h := pair_nonneg hpos v
  simp [pairing,sub_mulVec,dotProduct_sub,sqn] at h ⊢
  linarith

lemma binary_contraction {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n ℂ)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hs : P+Q=1) :
    (1-(P-Q)*(P-Q)).PosSemidef := by
  have hc : Commute P Q := by
    have he : Q=1-P := eq_sub_of_add_eq' hs
    rw [he]
    exact Commute.sub_right (Commute.one_right _) (Commute.refl _)
  have hprod : 0≤P*Q := hc.mul_nonneg (Matrix.nonneg_iff_posSemidef.mpr hp) (Matrix.nonneg_iff_posSemidef.mpr hq)
  have he : 1-(P-Q)*(P-Q) = (4:ℂ) • (P*Q) := by
    have hh : 1 = (P+Q)*(P+Q) := by rw [hs,Matrix.one_mul]
    rw [hh]
    noncomm_ring [hc.eq]
    rw [← Int.cast_smul_eq_zsmul ℂ]
    norm_num
  rw [he]
  exact (Matrix.nonneg_iff_posSemidef.mp hprod).smul (by norm_num [Complex.nonneg_iff])

lemma pairing_sum {n : Type*} [Fintype n] (u v : n → ℂ) :
    pairing u v = ∑ i, ((u i).re*(v i).re+(u i).im*(v i).im) := by
  unfold pairing dotProduct
  simp only [Complex.re_sum,Complex.mul_re,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ((starRingEnd ℂ) (u i)).re * (v i).re - ((starRingEnd ℂ) (u i)).im * (v i).im = _
  simp [Complex.conj_re,Complex.conj_im]

lemma sqn_sum {n : Type*} [Fintype n] (u : n → ℂ) :
    sqn u = ∑ i, ((u i).re^2+(u i).im^2) := by
  change pairing u u = _
  rw [pairing_sum]
  simp [pow_two]

lemma pairing_young {n : Type*} [Fintype n] (u v : n → ℂ) :
    pairing u v ≤ sqn u + sqn v/4 := by
  rw [pairing_sum,sqn_sum,sqn_sum,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg ((u i).re-(v i).re/2),sq_nonneg ((u i).im-(v i).im/2)]

lemma pairing_add {n : Type*} [Fintype n] (u v w : n → ℂ) :
    pairing u (v+w) = pairing u v + pairing u w := by
  simp only [pairing_sum, ← Finset.sum_add_distrib, Pi.add_apply, Complex.add_re,Complex.add_im]
  apply Finset.sum_congr rfl
  intro i _; ring

lemma pairing_sub {n : Type*} [Fintype n] (u v w : n → ℂ) :
    pairing u (v-w) = pairing u v - pairing u w := by
  simp only [pairing_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Complex.sub_re,Complex.sub_im]
  apply Finset.sum_congr rfl
  intro i _; ring

lemma sqn_parallelogram {n : Type*} [Fintype n] (v w : n → ℂ) :
    sqn (v+w)+sqn (v-w) = 2*(sqn v+sqn w) := by
  simp only [sqn_sum,Pi.add_apply,Pi.sub_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

lemma chsh_vectors {n : Type*} [Fintype n] (u v : Fin 2 → n → ℂ)
    (hu : ∀ i, sqn (u i) ≤ 1) (hv : ∀ i, sqn (v i) ≤ 1) :
    pairing (u 0) (v 0)+pairing (u 0) (v 1)+pairing (u 1) (v 0)-pairing (u 1) (v 1) ≤ 3 := by
  have h1 := pairing_young (u 0) (v 0+v 1)
  have h2 := pairing_young (u 1) (v 0-v 1)
  rw [pairing_add] at h1
  rw [pairing_sub] at h2
  linarith only [h1,h2,hu 0,hu 1,hv 0,hv 1,sqn_parallelogram (v 0) (v 1)]

abbrev QMat (n : Type*) := Matrix n n ℂ

def effect {n : Type*} [Fintype n] (F : QMat n) : QMat n := Fᴴ*F

def observable {n : Type*} [Fintype n] (F : Bool → QMat n) : QMat n := effect (F false)-effect (F true)

lemma effect_psd {n : Type*} [Fintype n] (F : QMat n) : (effect F).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self F

lemma observable_hermitian {n : Type*} [Fintype n] (F : Bool → QMat n) : (observable F)ᴴ=observable F := by
  simp [observable,effect,Matrix.conjTranspose_mul]

lemma pairing_mulVec {n : Type*} [Fintype n] (A B : QMat n) (v : n → ℂ) :
    pairing (A *ᵥ v) (B *ᵥ v) = pairing v ((Aᴴ*B) *ᵥ v) := by
  unfold pairing
  rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,← dotProduct_mulVec]

lemma prob_pairing {n m : Type*} [Fintype n] [Fintype m] (A : QMat n) (B : QMat m) (v : n×m → ℂ) :
    sqn ((A ⊗ₖ B) *ᵥ v) = pairing v ((effect A ⊗ₖ effect B) *ᵥ v) := by
  rw [sqn_mulVec,conjTranspose_kronecker,← mul_kronecker_mul]
  rfl

lemma corr_pairing {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Bool → QMat n) (B : Bool → QMat m) (v : n×m → ℂ) :
    (∑ a : Bool, ∑ b : Bool, sign a*sign b*sqn ((A a ⊗ₖ B b) *ᵥ v)) =
      pairing ((observable A ⊗ₖ (1:QMat m)) *ᵥ v) (((1:QMat n) ⊗ₖ observable B) *ᵥ v) := by
  simp_rw [prob_pairing]
  rw [pairing_mulVec,conjTranspose_kronecker,observable_hermitian,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have h1 : observable A ⊗ₖ observable B =
      (effect (A false) ⊗ₖ effect (B false))-(effect (A true) ⊗ₖ effect (B false))-
      ((effect (A false) ⊗ₖ effect (B true))-(effect (A true) ⊗ₖ effect (B true))) := by
    unfold observable
    ext i j
    simp [Matrix.kronecker_apply,Matrix.sub_apply]
    ring
  rw [h1]
  simp [sign,Matrix.sub_mulVec,pairing_sub]
  ring

lemma liftA_contraction {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Bool → QMat n) (hA : effect (A false)+effect (A true)=1) (v : n×m → ℂ) :
    sqn ((observable A ⊗ₖ (1:QMat m)) *ᵥ v) ≤ sqn v := by
  apply contraction
  · simp [conjTranspose_kronecker,observable_hermitian]
  have he : (1 : QMat (n×m)) - (observable A ⊗ₖ (1:QMat m))*(observable A ⊗ₖ (1:QMat m)) =
      (1-observable A*observable A) ⊗ₖ (1:QMat m) := by
    rw [← mul_kronecker_mul,Matrix.one_mul]
    have hOne : (1 : QMat (n×m)) = (1 : QMat n) ⊗ₖ (1 : QMat m) := one_kronecker_one.symm
    rw [hOne]
    ext i j
    simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply]
    ring
  rw [he]
  exact (binary_contraction _ _ (effect_psd _) (effect_psd _) hA).kronecker Matrix.PosSemidef.one

lemma liftB_contraction {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (B : Bool → QMat m) (hB : effect (B false)+effect (B true)=1) (v : n×m → ℂ) :
    sqn (((1:QMat n) ⊗ₖ observable B) *ᵥ v) ≤ sqn v := by
  apply contraction
  · simp [conjTranspose_kronecker,observable_hermitian]
  have he : (1 : QMat (n×m)) - ((1:QMat n) ⊗ₖ observable B)*((1:QMat n) ⊗ₖ observable B) =
      (1:QMat n) ⊗ₖ (1-observable B*observable B) := by
    rw [← mul_kronecker_mul,Matrix.one_mul]
    have hOne : (1 : QMat (n×m)) = (1 : QMat n) ⊗ₖ (1 : QMat m) := one_kronecker_one.symm
    rw [hOne]
    ext i j
    simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply]
    ring
  rw [he]
  exact Matrix.PosSemidef.one.kronecker (binary_contraction _ _ (effect_psd _) (effect_psd _) hB)

lemma sqn_normSq {n : Type*} [Fintype n] (v : n → ℂ) : sqn v = ∑ i, Complex.normSq (v i) := by
  rw [sqn_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.normSq_apply,pow_two]

lemma quantum_corr_upper (p : Bin) (hp : copeIsQuantum p) : corrValue p ≤ 3 := by
  obtain ⟨dA,dB,state,alice,bob,hn,hA,hB,hp⟩ := hp
  let A : Fin 2 → Bool → QMat (Fin dA) := fun x a => Matrix.of (alice x a)
  let B : Fin 2 → Bool → QMat (Fin dB) := fun y b => Matrix.of (bob y b)
  let v : Fin dA × Fin dB → ℂ := fun i => state i.1 i.2
  have hv : sqn v=1 := by
    rw [sqn_normSq,Fintype.sum_prod_type]
    exact hn
  have ha (x : Fin 2) : effect (A x false)+effect (A x true)=1 := by
    ext i u
    simpa [A,effect,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,add_comm] using hA x i u
  have hb (y : Fin 2) : effect (B y false)+effect (B y true)=1 := by
    ext j v
    simpa [B,effect,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,add_comm] using hB y j v
  have hprob (x y : Fin 2) (a b : Bool) : p x y a b = sqn ((A x a ⊗ₖ B y b) *ᵥ v) := by
    rw [hp,sqn_normSq,Fintype.sum_prod_type]
    simp [A,B,v,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  let u : Fin 2 → Fin dA × Fin dB → ℂ := fun x => (observable (A x) ⊗ₖ (1:QMat (Fin dB))) *ᵥ v
  let w : Fin 2 → Fin dA × Fin dB → ℂ := fun y => ((1:QMat (Fin dA)) ⊗ₖ observable (B y)) *ᵥ v
  have hu (x : Fin 2) : sqn (u x)≤1 := (liftA_contraction (A x) (ha x) v).trans_eq hv
  have hw (y : Fin 2) : sqn (w y)≤1 := (liftB_contraction (B y) (hb y) v).trans_eq hv
  have hpair (x y : Fin 2) : (∑ a : Bool, ∑ b : Bool, sign a*sign b*p x y a b) = pairing (u x) (w y) := by
    simp_rw [hprob]
    exact corr_pairing (A x) (B y) v
  have he : corrValue p = ∑ x : Fin 2, ∑ y : Fin 2, csign x y * pairing (u x) (w y) := by
    unfold corrValue
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [← hpair, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he]
  norm_num [Fin.sum_univ_two,csign]
  have h := chsh_vectors u w hu hw
  linarith
