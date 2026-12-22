import D5Algebra
import D5SOS

open scoped Matrix BigOperators Kronecker

def d5Left {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  A ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)

def d5Right {dA dB : ℕ} (B : Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ B

def d5actA {dA dB : ℕ} (U : Matrix (Fin dA) (Fin dA) ℂ)
    (ψ : Fin dA × Fin dB → ℂ) (ij : Fin dA × Fin dB) : ℂ :=
  ∑ k : Fin dA, U ij.1 k * ψ (k,ij.2)

def d5actB {dA dB : ℕ} (U : Matrix (Fin dB) (Fin dB) ℂ)
    (ψ : Fin dA × Fin dB → ℂ) (ij : Fin dA × Fin dB) : ℂ :=
  ∑ k : Fin dB, U ij.2 k * ψ (ij.1,k)

theorem d5actA_eq {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (ψ : Fin dA × Fin dB → ℂ) : d5actA A ψ=(d5Left A).mulVec ψ := by
  funext ⟨i,j⟩
  simp [d5actA,d5Left,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

theorem d5actB_eq {dA dB : ℕ} (B : Matrix (Fin dB) (Fin dB) ℂ)
    (ψ : Fin dA × Fin dB → ℂ) : d5actB B ψ=(d5Right B).mulVec ψ := by
  funext ⟨i,j⟩
  simp [d5actB,d5Right,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply]

theorem d5Left_one (dA dB : ℕ) : @d5Left dA dB 1=1 := Matrix.one_kronecker_one
theorem d5Right_one (dA dB : ℕ) : @d5Right dA dB 1=1 := Matrix.one_kronecker_one

theorem d5Left_mul {dA dB : ℕ} (A C : Matrix (Fin dA) (Fin dA) ℂ) :
    @d5Left dA dB (A*C)=d5Left A*d5Left C := by
  unfold d5Left
  rw [← Matrix.mul_kronecker_mul,one_mul]

theorem d5Right_mul {dA dB : ℕ} (B D : Matrix (Fin dB) (Fin dB) ℂ) :
    @d5Right dA dB (B*D)=d5Right B*d5Right D := by
  unfold d5Right
  rw [← Matrix.mul_kronecker_mul,one_mul]

theorem d5Left_add {dA dB : ℕ} (A C : Matrix (Fin dA) (Fin dA) ℂ) :
    @d5Left dA dB (A+C)=d5Left A+d5Left C := by
  unfold d5Left
  rw [Matrix.add_kronecker]

theorem d5Right_add {dA dB : ℕ} (B D : Matrix (Fin dB) (Fin dB) ℂ) :
    @d5Right dA dB (B+D)=d5Right B+d5Right D := by
  unfold d5Right
  rw [Matrix.kronecker_add]

theorem d5Left_sub {dA dB : ℕ} (A C : Matrix (Fin dA) (Fin dA) ℂ) :
    @d5Left dA dB (A-C)=d5Left A-d5Left C := by
  ext i j
  simp [d5Left,Matrix.kroneckerMap_apply,sub_mul]

theorem d5Right_sub {dA dB : ℕ} (B D : Matrix (Fin dB) (Fin dB) ℂ) :
    @d5Right dA dB (B-D)=d5Right B-d5Right D := by
  ext i j
  simp [d5Right,Matrix.kroneckerMap_apply,mul_sub]

theorem d5Left_smul {dA dB : ℕ} (z : ℂ) (A : Matrix (Fin dA) (Fin dA) ℂ) :
    @d5Left dA dB (z • A)=z • d5Left A := by
  unfold d5Left
  rw [Matrix.smul_kronecker]

theorem d5Right_smul {dA dB : ℕ} (z : ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    @d5Right dA dB (z • B)=z • d5Right B := by
  unfold d5Right
  rw [Matrix.kronecker_smul]

theorem d5Left_adj {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ) :
    (@d5Left dA dB A).conjTranspose=d5Left A.conjTranspose := by
  unfold d5Left
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem d5Right_adj {dA dB : ℕ} (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (@d5Right dA dB B).conjTranspose=d5Right B.conjTranspose := by
  unfold d5Right
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem d5commute {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) : d5Left A*d5Right B=d5Right B*d5Left A := by
  unfold d5Left d5Right
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,one_mul,one_mul,mul_one]

abbrev d5measurement (d : ℕ) := Fin 2 → Matrix (Fin d) (Fin d) ℂ

def d5proj {d : ℕ} (P : d5measurement d) : Prop :=
  (∀ a,(P a).conjTranspose=P a) ∧
  (∀ a b,P a*P b=if a=b then P a else 0) ∧
  ∑ a,P a=1

def d5valid {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (P : Fin 2 → d5measurement dA) (Q : Fin 2 → d5measurement dB) : Prop :=
  d5N ψ=1 ∧ (∀ x,d5proj (P x)) ∧ (∀ y,d5proj (Q y))

def d5obs {d : ℕ} (P : d5measurement d) : Matrix (Fin d) (Fin d) ℂ := P 0-P 1

theorem d5obs_adj {d : ℕ} (P : d5measurement d) (h : d5proj P) :
    (d5obs P).conjTranspose=d5obs P := by
  unfold d5obs
  rw [Matrix.conjTranspose_sub,h.1 0,h.1 1]

theorem d5proj_sum {d : ℕ} (P : d5measurement d) (h : d5proj P) : P 0+P 1=1 := by
  have hs := h.2.2
  change (∑ a : Fin 2, P a)=1 at hs
  rw [Fin.sum_univ_two] at hs
  exact hs

theorem d5obs_sq {d : ℕ} (P : d5measurement d) (h : d5proj P) : d5obs P*d5obs P=1 := by
  have h00 : P 0*P 0=P 0 := by simpa using h.2.1 0 0
  have h11 : P 1*P 1=P 1 := by simpa using h.2.1 1 1
  have h01 : P 0*P 1=0 := by simpa using h.2.1 0 1
  have h10 : P 1*P 0=0 := by simpa using h.2.1 1 0
  unfold d5obs
  rw [sub_mul,mul_sub,mul_sub,h00,h01,h10,h11,sub_zero,zero_sub,sub_neg_eq_add,d5proj_sum P h]

noncomputable def d5rawObs {d : ℕ} (P : d5measurement d) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ a : Fin 2, Complex.exp (((2:ℂ)*(Real.pi:ℂ)*Complex.I*(a.val:ℂ))/ (2:ℂ)) • P a

theorem d5rawObs_eq {d : ℕ} (P : d5measurement d) : d5rawObs P=d5obs P := by
  unfold d5rawObs d5obs
  rw [Fin.sum_univ_two]
  norm_num only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,mul_zero,zero_div,Complex.exp_zero,one_smul,mul_one]
  have h : ((2:ℂ)*(Real.pi:ℂ)*Complex.I)/2=(Real.pi:ℂ)*Complex.I := by ring
  rw [h,Complex.exp_pi_mul_I,neg_one_smul,sub_eq_add_neg]

def d5prob {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) : ℝ :=
  d5dot ψ ((d5Left A*d5Right B).mulVec ψ)

theorem d5prob_raw {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    d5prob ψ A B=(∑ ij, star (ψ ij)*d5actA A (d5actB B ψ) ij).re := by
  unfold d5prob d5dot
  rw [d5actA_eq,d5actB_eq,Matrix.mulVec_mulVec]

theorem d5prob_add_left {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (A C : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    d5prob ψ (A+C) B=d5prob ψ A B+d5prob ψ C B := by
  simp only [d5prob,d5Left_add,add_mul,Matrix.add_mulVec,d5dot_add_right]

theorem d5prob_add_right {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B D : Matrix (Fin dB) (Fin dB) ℂ) :
    d5prob ψ A (B+D)=d5prob ψ A B+d5prob ψ A D := by
  simp only [d5prob,d5Right_add,mul_add,Matrix.add_mulVec,d5dot_add_right]

theorem d5prob_sub_left {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (A C : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    d5prob ψ (A-C) B=d5prob ψ A B-d5prob ψ C B := by
  simp only [d5prob,d5Left_sub,sub_mul,Matrix.sub_mulVec,d5dot_sub_right]

theorem d5prob_sub_right {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B D : Matrix (Fin dB) (Fin dB) ℂ) :
    d5prob ψ A (B-D)=d5prob ψ A B-d5prob ψ A D := by
  simp only [d5prob,d5Right_sub,mul_sub,Matrix.sub_mulVec,d5dot_sub_right]

theorem d5prob_total {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (P : d5measurement dA) (Q : d5measurement dB) (hψ : d5N ψ=1)
    (hP : d5proj P) (hQ : d5proj Q) :
    d5prob ψ (P 0) (Q 0)+d5prob ψ (P 0) (Q 1)+
    d5prob ψ (P 1) (Q 0)+d5prob ψ (P 1) (Q 1)=1 := by
  calc
    _ = d5prob ψ (P 0+P 1) (Q 0+Q 1) := by rw [d5prob_add_left,d5prob_add_right,d5prob_add_right]; ring
    _ = 1 := by
      rw [d5proj_sum P hP,d5proj_sum Q hQ]
      simp only [d5prob,d5Left_one,d5Right_one,one_mul,Matrix.one_mulVec,←d5N_dot,hψ]

theorem d5corr {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (P : d5measurement dA) (Q : d5measurement dB) (hP : d5proj P) :
    d5dot ((d5Left (d5obs P)).mulVec ψ) ((d5Right (d5obs Q)).mulVec ψ) =
      d5prob ψ (P 0) (Q 0)-d5prob ψ (P 0) (Q 1)-
      d5prob ψ (P 1) (Q 0)+d5prob ψ (P 1) (Q 1) := by
  have hAdj : (@d5Left dA dB (d5obs P)).conjTranspose=d5Left (d5obs P) := by rw [d5Left_adj,d5obs_adj P hP]
  rw [d5dot_hermitian _ hAdj,Matrix.mulVec_mulVec]
  change d5prob ψ (d5obs P) (d5obs Q)=_
  rw [d5obs,d5obs,d5prob_sub_left,d5prob_sub_right,d5prob_sub_right]
  ring

noncomputable def d5dist (xy : Fin 2 × Fin 2) : ℝ :=
  (if xy.1=1 ∧ xy.2=1 then d5t else 1)/(3+d5t)

def d5accept (x y a b : Fin 2) : Bool :=
  if x=1 ∧ y=1 then decide (a≠b) else decide (a=b)

theorem d5dist_nonneg (xy : Fin 2 × Fin 2) : 0 ≤ d5dist xy := by
  unfold d5dist
  split <;> positivity [d5t_pos]

theorem d5dist_sum : ∑ xy, d5dist xy=1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,d5dist]
  norm_num
  field_simp [show (3+d5t) ≠ 0 by linarith [d5t_pos]]
  ring

noncomputable def d5score {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (P : Fin 2 → d5measurement dA) (Q : Fin 2 → d5measurement dB) : ℝ :=
  ∑ xy : Fin 2 × Fin 2, d5dist xy *
    ∑ ab : Fin 2 × Fin 2, if d5accept xy.1 xy.2 ab.1 ab.2=true then
      (∑ ij, star (ψ ij)*d5actA (P xy.1 ab.1) (d5actB (Q xy.2 ab.2) ψ) ij).re else 0

theorem d5equal_pair {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (P : d5measurement dA) (Q : d5measurement dB)
    (hψ : d5N ψ=1) (hP : d5proj P) (hQ : d5proj Q) :
    d5prob ψ (P 0) (Q 0)+d5prob ψ (P 1) (Q 1)=
      (1+d5dot ((d5Left (d5obs P)).mulVec ψ) ((d5Right (d5obs Q)).mulVec ψ))/2 := by
  rw [d5corr ψ P Q hP]
  linarith [d5prob_total ψ P Q hψ hP hQ]

theorem d5different_pair {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (P : d5measurement dA) (Q : d5measurement dB)
    (hψ : d5N ψ=1) (hP : d5proj P) (hQ : d5proj Q) :
    d5prob ψ (P 0) (Q 1)+d5prob ψ (P 1) (Q 0)=
      (1-d5dot ((d5Left (d5obs P)).mulVec ψ) ((d5Right (d5obs Q)).mulVec ψ))/2 := by
  rw [d5corr ψ P Q hP]
  linarith [d5prob_total ψ P Q hψ hP hQ]

theorem d5score_eq {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ)
    (P : Fin 2 → d5measurement dA) (Q : Fin 2 → d5measurement dB) (h : d5valid ψ P Q) :
    d5score ψ P Q = 1/2 + d5C
      ((d5Left (d5obs (P 0))).mulVec ψ) ((d5Left (d5obs (P 1))).mulVec ψ)
      ((d5Right (d5obs (Q 0))).mulVec ψ) ((d5Right (d5obs (Q 1))).mulVec ψ)/(2*(3+d5t)) := by
  unfold d5score
  simp_rw [← d5prob_raw]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,d5dist,d5accept]
  norm_num
  rw [d5equal_pair ψ (P 0) (Q 0) h.1 (h.2.1 0) (h.2.2 0),
      d5equal_pair ψ (P 0) (Q 1) h.1 (h.2.1 0) (h.2.2 1),
      d5equal_pair ψ (P 1) (Q 0) h.1 (h.2.1 1) (h.2.2 0),
      d5different_pair ψ (P 1) (Q 1) h.1 (h.2.1 1) (h.2.2 1)]
  unfold d5C
  field_simp [show (3+d5t)≠0 by linarith [d5t_pos]]
  ring
