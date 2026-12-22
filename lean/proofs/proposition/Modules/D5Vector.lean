import Mathlib

open scoped Matrix BigOperators

def d5dot {ι : Type} [Fintype ι] (x y : ι → ℂ) : ℝ :=
  (∑ i, star (x i) * y i).re

def d5N {ι : Type} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

theorem d5dot_symm {ι : Type} [Fintype ι] (x y : ι → ℂ) : d5dot x y=d5dot y x := by
  unfold d5dot
  rw [Complex.re_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re]
  ring

theorem d5dot_add_left {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    d5dot (x+y) z=d5dot x z+d5dot y z := by
  simp [d5dot,Pi.add_apply,star_add,add_mul,Finset.sum_add_distrib]

theorem d5dot_add_right {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    d5dot x (y+z)=d5dot x y+d5dot x z := by
  simp [d5dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem d5dot_sub_left {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    d5dot (x-y) z=d5dot x z-d5dot y z := by
  simp [d5dot,Pi.sub_apply,star_sub,sub_mul,Finset.sum_sub_distrib]

theorem d5dot_sub_right {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    d5dot x (y-z)=d5dot x y-d5dot x z := by
  simp [d5dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem d5dot_smul_left {ι : Type} [Fintype ι] (r : ℝ) (x y : ι → ℂ) :
    d5dot ((r:ℂ) • x) y=r*d5dot x y := by
  unfold d5dot
  rw [Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply,smul_eq_mul,star_mul,Complex.mul_re,Complex.mul_im]
  ring

theorem d5dot_smul_right {ι : Type} [Fintype ι] (r : ℝ) (x y : ι → ℂ) :
    d5dot x ((r:ℂ) • y)=r*d5dot x y := by
  rw [d5dot_symm x ((r:ℂ) • y),d5dot_smul_left,d5dot_symm y x]

theorem d5N_dot {ι : Type} [Fintype ι] (x : ι → ℂ) : d5N x=d5dot x x := by
  unfold d5N d5dot
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re,Complex.normSq_apply]

theorem d5N_nonneg {ι : Type} [Fintype ι] (x : ι → ℂ) : 0 ≤ d5N x := by
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

theorem d5N_eq_zero {ι : Type} [Fintype ι] (x : ι → ℂ) (h : d5N x=0) : x=0 := by
  funext i
  apply Complex.normSq_eq_zero.mp
  have hle : Complex.normSq (x i) ≤ d5N x :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)
  rw [h] at hle
  exact le_antisymm hle (Complex.normSq_nonneg (x i))

theorem d5dot_adj {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    d5dot (M.mulVec x) y=d5dot x (M.conjTranspose.mulVec y) := by
  unfold d5dot Matrix.mulVec dotProduct
  simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum,Matrix.conjTranspose_apply]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem d5N_involution {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose=A) (h2 : A*A=1) (ψ : ι → ℂ) :
    d5N (A.mulVec ψ)=d5N ψ := by
  rw [d5N_dot,d5dot_adj,hA,Matrix.mulVec_mulVec,h2,Matrix.one_mulVec,←d5N_dot]

theorem d5dot_hermitian {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose=A) (x y : ι → ℂ) :
    d5dot (A.mulVec x) y=d5dot x (A.mulVec y) := by
  rw [d5dot_adj,hA]

theorem d5dot_zero_left {ι : Type} [Fintype ι] (x : ι → ℂ) : d5dot 0 x=0 := by
  simp [d5dot]

theorem d5dot_zero_right {ι : Type} [Fintype ι] (x : ι → ℂ) : d5dot x 0=0 := by
  simp [d5dot]
