import Target
import D5Faithful

open scoped Matrix BigOperators

theorem d5word_A {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA)
    (hP : ∀ x,d5proj (P x)) (w : List (Fin 2 × Bool)) :
    w.foldr (fun letter vec => d5actA (if letter.2=true then (d5rawObs (P letter.1)).conjTranspose else d5rawObs (P letter.1)) vec) ψ =
      d5word (d5opA P 0) (d5opA P 1) ψ w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨i,b⟩
    simp only [List.foldr_cons]
    rw [ih]
    simp only [d5rawObs_eq,d5obs_adj (P i) (hP i),ite_self,d5actA_eq]
    have he : @d5opA dA dB P i=d5select (d5opA P 0) (d5opA P 1) i := by
      fin_cases i <;> rfl
    exact congrArg (fun M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ => M.mulVec (d5word (d5opA P 0) (d5opA P 1) ψ rest)) he

theorem d5word_B {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (Q : Fin 2 → d5measurement dB)
    (hQ : ∀ y,d5proj (Q y)) (w : List (Fin 2 × Bool)) :
    w.foldr (fun letter vec => d5actB (if letter.2=true then (d5rawObs (Q letter.1)).conjTranspose else d5rawObs (Q letter.1)) vec) ψ =
      d5word (d5opB Q 0) (d5opB Q 1) ψ w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨i,b⟩
    simp only [List.foldr_cons]
    rw [ih]
    simp only [d5rawObs_eq,d5obs_adj (Q i) (hQ i),ite_self,d5actB_eq]
    have he : @d5opB dA dB Q i=d5select (d5opB Q 0) (d5opB Q 1) i := by
      fin_cases i <;> rfl
    exact congrArg (fun M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ => M.mulVec (d5word (d5opB Q 0) (d5opB Q 1) ψ rest)) he

theorem d5exact_A (w : List (Fin 2 × Bool)) : d5marked w=1 ↔
    ∀ (dA dB : ℕ) (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA) (Q : Fin 2 → d5measurement dB),
      d5optimal ψ P Q →
      w.foldr (fun letter vec => d5actA (if letter.2=true then (d5rawObs (P letter.1)).conjTranspose else d5rawObs (P letter.1)) vec) ψ=ψ := by
  constructor
  · intro hw dA dB ψ P Q h
    rw [d5word_A ψ P h.1.2.1]
    exact d5word_rel _ _ ψ (d5opA_sq P h.1.2.1 0) (d5opA_sq P h.1.2.1 1) (d5optimal_fifth ψ P Q h).1 w hw
  · intro h
    have hψ := h 2 2 d5psi d5P d5Q d5witness_optimal
    rw [d5word_A d5psi d5P d5witness_valid.2.1] at hψ
    rw [d5word_orbit _ _ _ (d5opA_sq d5P d5witness_valid.2.1 0) (d5opA_sq d5P d5witness_valid.2.1 1)
      (d5optimal_fifth d5psi d5P d5Q d5witness_optimal).1,d5witness_ops.1,d5witness_ops.2.1] at hψ
    exact d5A_orbit_faithful _ hψ

theorem d5exact_B (w : List (Fin 2 × Bool)) : d5marked w=1 ↔
    ∀ (dA dB : ℕ) (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA) (Q : Fin 2 → d5measurement dB),
      d5optimal ψ P Q →
      w.foldr (fun letter vec => d5actB (if letter.2=true then (d5rawObs (Q letter.1)).conjTranspose else d5rawObs (Q letter.1)) vec) ψ=ψ := by
  constructor
  · intro hw dA dB ψ P Q h
    rw [d5word_B ψ Q h.1.2.2]
    exact d5word_rel _ _ ψ (d5opB_sq Q h.1.2.2 0) (d5opB_sq Q h.1.2.2 1) (d5optimal_fifth ψ P Q h).2 w hw
  · intro h
    have hψ := h 2 2 d5psi d5P d5Q d5witness_optimal
    rw [d5word_B d5psi d5Q d5witness_valid.2.2] at hψ
    rw [d5word_orbit _ _ _ (d5opB_sq d5Q d5witness_valid.2.2 0) (d5opB_sq d5Q d5witness_valid.2.2 1)
      (d5optimal_fifth d5psi d5P d5Q d5witness_optimal).2,d5witness_ops.2.2.1,d5witness_ops.2.2.2] at hψ
    exact d5B_orbit_faithful _ hψ

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨2,2,2,2,d5dist,d5accept,by decide,by decide,by decide,by decide,d5dist_nonneg,d5dist_sum,?_,?_⟩
  · exact ⟨2,2,d5psi,d5P,d5Q,d5witness_optimal⟩
  · exact ⟨d5mark,d5mark,d5mark_generates,d5mark_generates,d5exact_A,d5exact_B⟩
