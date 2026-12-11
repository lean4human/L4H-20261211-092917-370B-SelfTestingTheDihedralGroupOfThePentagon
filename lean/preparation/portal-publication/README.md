# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A nonlocal game that self-tests the dihedral group of the pentagon

## Original statement

    Construct a finite two-player nonlocal game whose optimal strategies self-test the dihedral group $D_5$ of the regular pentagon, of order ten.
    
    The game must attain its quantum value in a finite-dimensional strategy. For each side $X \in \{A,B\}$ choose one fixed generating family $(g_{X,i})_{i\in I_X}$ of $D_5$, indexed by that side's questions. If $w$ is a word in the question indices and their formal inverses, let $g_X(w)$ be its value in $D_5$, and let $U_X^S(w)$ be the ordered product of the corresponding generalized observables and their adjoints in strategy $S$, acting on side $X$ and tensored with the identity on the other side. Let $\operatorname{Opt}(\mathcal G)$ denote the set of all optimal strategies. Require, on each side and for every such word,
    $$
    g_X(w)=1\quad\Longleftrightarrow\quad
    \bigl(\forall S\in\operatorname{Opt}(\mathcal G)\bigr)\ U_X^S(w)|\psi_S\rangle=|\psi_S\rangle .
    $$
    Thus each optimal strategy induces the state-dependent action of the marked group, and the relations common to all optimal strategies give exactly the indicated group on each side.

## Source or original work

    David Cui, Arthur Mehta, Hamoon Mousavi and Seyed Sajjad Nezhadi. A generalization of CHSH and the algebraic structure of optimal strategies. Quantum, volume 4, article 346, 2020. Fixed fifth arXiv version, 21 September 2021. Section One point Four, Further work, item Four, page eight, first paragraph. See Question One point Four on page three and the exact state-dependent representation in Section Two point Four on page thirteen.

## Definitions and assumptions

    A game has finite nonempty question sets $I_A,I_B$ and answer sets $O_A,O_B$, a probability distribution $\pi$ on $I_A\times I_B$, and a binary winning predicate $V$ on question and answer tuples. Each answer set is indexed from zero. A strategy $S$ consists of a unit state $|\psi_S\rangle$ on a tensor product of finite-dimensional complex Hilbert spaces and one projective measurement per question on its own side. Write these measurements as $(P_{i,a})_{a\in O_A}$ and $(Q_{j,b})_{b\in O_B}$. Its winning probability is
    $$
    \nu(\mathcal G,S)=\sum_{i,j,a,b}\pi(i,j)V(i,j,a,b)
     \langle\psi_S|P_{i,a}\otimes Q_{j,b}|\psi_S\rangle .
    $$
    A strategy is optimal when its winning probability is at least that of every such strategy, with arbitrary finite local dimensions. For a side with $m$ answers and projectors $E_{i,a}$, the generalized observable for question $i$ is
    $$
    U_{X,i}=\sum_{a=0}^{m-1} \exp(2\pi\mathrm{i}a/m)\,E_{i,a}.
    $$
    The group-self-test condition uses exact state-dependent relations, with the word action restricted to the span of the vectors obtained by acting on the shared state.
