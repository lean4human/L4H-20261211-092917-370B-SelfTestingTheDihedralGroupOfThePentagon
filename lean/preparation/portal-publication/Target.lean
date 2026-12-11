import Mathlib

def wishpool_target_prop : Prop :=
  let measurement := fun (dim answers : ℕ) => Fin answers → Matrix (Fin dim) (Fin dim) ℂ
  let state := fun (dimA dimB : ℕ) => (Fin dimA × Fin dimB) → ℂ
  let projective := fun {dim answers : ℕ} (P : measurement dim answers) =>
    (∀ a, Matrix.conjTranspose (P a) = P a) ∧
    (∀ a b, P a * P b = (if a = b then P a else 0)) ∧
    (Finset.univ.sum P = 1)
  let strategy := fun {qA qB aA aB dA dB : ℕ}
      (psi : state dA dB) (P : Fin qA → measurement dA aA)
      (Q : Fin qB → measurement dB aB) =>
    (Finset.univ.sum (fun ij : Fin dA × Fin dB => Complex.normSq (psi ij)) = 1) ∧
    (∀ x, @projective dA aA (P x)) ∧ (∀ y, @projective dB aB (Q y))
  let actA := fun {dA dB : ℕ} (U : Matrix (Fin dA) (Fin dA) ℂ)
      (psi : state dA dB) (ij : Fin dA × Fin dB) =>
    Finset.univ.sum (fun k : Fin dA => U ij.1 k * psi (k, ij.2))
  let actB := fun {dA dB : ℕ} (U : Matrix (Fin dB) (Fin dB) ℂ)
      (psi : state dA dB) (ij : Fin dA × Fin dB) =>
    Finset.univ.sum (fun k : Fin dB => U ij.2 k * psi (ij.1, k))
  let score := fun {qA qB aA aB dA dB : ℕ}
      (distribution : (Fin qA × Fin qB) → ℝ)
      (accept : Fin qA → Fin qB → Fin aA → Fin aB → Bool)
      (psi : state dA dB) (P : Fin qA → measurement dA aA)
      (Q : Fin qB → measurement dB aB) =>
    Finset.univ.sum (fun xy : Fin qA × Fin qB => distribution xy *
      Finset.univ.sum (fun ab : Fin aA × Fin aB =>
        if accept xy.1 xy.2 ab.1 ab.2 = true then
          (Finset.univ.sum (fun ij : Fin dA × Fin dB => star (psi ij) *
            @actA dA dB (P xy.1 ab.1) (@actB dA dB (Q xy.2 ab.2) psi) ij)).re
        else 0))
  let observable := fun {dim answers : ℕ} (P : measurement dim answers) =>
    Finset.univ.sum (fun a : Fin answers =>
      let coefficient := Complex.exp
        (((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (a.val : ℂ)) / (answers : ℂ))
      coefficient • P a)
  let markedValue := fun {questions : ℕ} (mark : Fin questions → DihedralGroup 5)
      (word : List (Fin questions × Bool)) =>
    word.foldr (fun letter value =>
      (if letter.2 = true then (mark letter.1)⁻¹ else mark letter.1) * value)
      (1 : DihedralGroup 5)
  ∃ (qA qB aA aB : ℕ) (distribution : (Fin qA × Fin qB) → ℝ)
      (accept : Fin qA → Fin qB → Fin aA → Fin aB → Bool),
    let optimal := fun (dA dB : ℕ) (psi : state dA dB)
        (P : Fin qA → measurement dA aA) (Q : Fin qB → measurement dB aB) =>
      @strategy qA qB aA aB dA dB psi P Q ∧
      ∀ (eA eB : ℕ) (phi : state eA eB)
        (Pnew : Fin qA → measurement eA aA) (Qnew : Fin qB → measurement eB aB),
        @strategy qA qB aA aB eA eB phi Pnew Qnew →
          @score qA qB aA aB eA eB distribution accept phi Pnew Qnew ≤
            @score qA qB aA aB dA dB distribution accept psi P Q
    0 < qA ∧ 0 < qB ∧ 0 < aA ∧ 0 < aB ∧
    (∀ xy, 0 ≤ distribution xy) ∧ (Finset.univ.sum distribution = 1) ∧
    (∃ (dA dB : ℕ) (psi : state dA dB)
        (P : Fin qA → measurement dA aA) (Q : Fin qB → measurement dB aB),
        optimal dA dB psi P Q) ∧
    ∃ (markA : Fin qA → DihedralGroup 5) (markB : Fin qB → DihedralGroup 5),
      (∀ g, ∃ word, markedValue markA word = g) ∧
      (∀ g, ∃ word, markedValue markB word = g) ∧
      (∀ word, markedValue markA word = 1 ↔
        ∀ (dA dB : ℕ) (psi : state dA dB)
          (P : Fin qA → measurement dA aA) (Q : Fin qB → measurement dB aB),
          optimal dA dB psi P Q →
          word.foldr (fun letter vec =>
            let U := @observable dA aA (P letter.1)
            @actA dA dB (if letter.2 = true then Matrix.conjTranspose U else U) vec) psi = psi) ∧
      (∀ word, markedValue markB word = 1 ↔
        ∀ (dA dB : ℕ) (psi : state dA dB)
          (P : Fin qA → measurement dA aA) (Q : Fin qB → measurement dB aB),
          optimal dA dB psi P Q →
          word.foldr (fun letter vec =>
            let U := @observable dB aB (Q letter.1)
            @actB dA dB (if letter.2 = true then Matrix.conjTranspose U else U) vec) psi = psi)
