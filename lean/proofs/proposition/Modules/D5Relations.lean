import D5Algebra
import D5Vector

open scoped Matrix BigOperators

theorem d5fifth_of_pair {ι : Type} [Fintype ι] [DecidableEq ι]
    (R S : Matrix ι ι ℂ) (ψ : ι → ℂ) (hRS : R*S=1)
    (hrel : R.mulVec ψ+S.mulVec ψ=(d5t:ℂ) • ψ) :
    (R^5).mulVec ψ=ψ := by
  let v := fun k : ℕ => (R^k).mulVec ψ
  have hrec (k : ℕ) : v (k+2)+v k=(d5t:ℂ) • v (k+1) := by
    have hmR : R^(k+1)*R=R^(k+2) := (pow_succ R (k+1)).symm
    have hmS : R^(k+1)*S=R^k := by rw [pow_succ,mul_assoc,hRS,mul_one]
    have h := congrArg (fun x => (R^(k+1)).mulVec x) hrel
    simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_smul,hmR,hmS] at h
    exact h
  have ht2 : (d5t:ℂ)^2+(d5t:ℂ)=1 := by exact_mod_cast d5t_eq
  have h05 : v 5=v 0 := by
    funext i
    have h0 := congrFun (hrec 0) i
    have h1 := congrFun (hrec 1) i
    have h2 := congrFun (hrec 2) i
    have h3 := congrFun (hrec 3) i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h0 h1 h2 h3
    have e2 : v 2 i=(d5t:ℂ)*v 1 i-v 0 i := eq_sub_of_add_eq h0
    have e3 : v 3 i=(d5t:ℂ)*v 2 i-v 1 i := eq_sub_of_add_eq h1
    have e4 : v 4 i=(d5t:ℂ)*v 3 i-v 2 i := eq_sub_of_add_eq h2
    have e5 : v 5 i=(d5t:ℂ)*v 4 i-v 3 i := eq_sub_of_add_eq h3
    have e3s : v 3 i=-(d5t:ℂ)*v 1 i-(d5t:ℂ)*v 0 i := by
      rw [e3,e2]
      linear_combination (v 1 i)*ht2
    have e4s : v 4 i= -v 1 i+(d5t:ℂ)*v 0 i := by
      rw [e4,e3s,e2]
      linear_combination -(v 1 i+v 0 i)*ht2
    rw [e5,e4s,e3s]
    linear_combination (v 0 i)*ht2
  simpa [v] using h05

theorem d5pair_from_matching {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) (ψ : ι → ℂ)
    (hA : A*A=1) (hB : B*B=1) (hC : C*C=1)
    (hAC : A*C=C*A) (hBC : B*C=C*B)
    (h : A.mulVec ψ+B.mulVec ψ=(d5g:ℂ) • C.mulVec ψ) :
    (A*B).mulVec ψ+(B*A).mulVec ψ=(d5t:ℂ) • ψ := by
  have hsum : (A+B).mulVec ψ=(d5g:ℂ) • C.mulVec ψ := by rw [Matrix.add_mulVec,h]
  have hcomm : (A+B)*C=C*(A+B) := by
    rw [add_mul,mul_add,hAC,hBC]
  have hsq : ((A+B)*(A+B)).mulVec ψ=((d5g:ℂ)^2) • ψ := by
    calc
      _ = (A+B).mulVec ((A+B).mulVec ψ) := by rw [Matrix.mulVec_mulVec]
      _ = (A+B).mulVec ((d5g:ℂ) • C.mulVec ψ) := congrArg (A+B).mulVec hsum
      _ = (d5g:ℂ) • ((A+B).mulVec (C.mulVec ψ)) := Matrix.mulVec_smul _ _ _
      _ = (d5g:ℂ) • C.mulVec ((A+B).mulVec ψ) := by simp only [Matrix.mulVec_mulVec,hcomm]
      _ = (d5g:ℂ) • C.mulVec ((d5g:ℂ) • C.mulVec ψ) := by rw [hsum]
      _ = ((d5g:ℂ)^2) • ψ := by
        rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,hC,Matrix.one_mulVec,smul_smul,pow_two]
  have hgs : (d5g:ℂ)^2=2+(d5t:ℂ) := by exact_mod_cast d5g_sq
  rw [add_mul,mul_add,mul_add,hA,hB,hgs] at hsq
  simp only [Matrix.add_mulVec,Matrix.one_mulVec,add_smul] at hsq
  funext i
  have h_i := congrFun hsq i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h_i ⊢
  linear_combination h_i

theorem d5fifth_from_matching {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) (ψ : ι → ℂ)
    (hA : A*A=1) (hB : B*B=1) (hC : C*C=1)
    (hAC : A*C=C*A) (hBC : B*C=C*B)
    (h : A.mulVec ψ+B.mulVec ψ=(d5g:ℂ) • C.mulVec ψ) :
    ((A*B)^5).mulVec ψ=ψ := by
  have hRS : (A*B)*(B*A)=1 := by rw [mul_assoc,←mul_assoc B B A,hB,one_mul,hA]
  exact d5fifth_of_pair (A*B) (B*A) ψ hRS (d5pair_from_matching A B C ψ hA hB hC hAC hBC h)
