# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ghosal–Das–Banerjee’s exact critical concurrence for universal quantum teleportation

## Original statement

    Determine the exact critical concurrence when a qubit channel acts on Bob’s half of a nonmaximally entangled two-qubit pure state. Prove that the threshold is
    
    $$C_*=\frac{\sqrt{5-2\sqrt{3}}}{3}.$$
    
    For every $a\in(1/2,1)$, show that any qubit channel producing a shared state useful for universal quantum teleportation requires $C(a)>C_*$. Conversely, whenever $C(a)>C_*$, show that some non-unital qubit channel produces such a state.

## Source or original work

    Arkaprabha Ghosal, Debarshi Das and Subhashish Banerjee. Characterizing qubit channels in the context of quantum teleportation. Phys. Rev. A 103, 052422 (2021). DOI 10.1103/PhysRevA.103.052422. arXiv:2102.02054v2. Section V.B, p. 15, Conjecture 1 and the immediately following question about the precise critical value.

## Definitions and assumptions

    Alice and Bob start with $|\Psi_a\rangle=\sqrt a\,|00\rangle+\sqrt{1-a}\,|11\rangle$, where $1/2<a<1$ and the initial concurrence is $C(a)=2\sqrt{a(1-a)}$. A qubit channel $\Lambda$ has a finite Kraus family $(K_k)_{k=0}^{m-1}$ with $K_k\in\mathbb C^{2\times 2}$ and $\sum_k K_k^\dagger K_k=I_2$. It is non-unital if $\sum_k K_k K_k^\dagger\ne I_2$.
    
    The output is
    
    $$\rho_f=(\operatorname{id}\otimes\Lambda)(|\Psi_a\rangle\langle\Psi_a|)=\sum_k (I_2\otimes K_k)|\Psi_a\rangle\langle\Psi_a|(I_2\otimes K_k)^\dagger.$$
    
    Write $T_{ij}(\rho)=\operatorname{Re}\operatorname{Tr}[\rho(\sigma_i\otimes\sigma_j)]$, where the $\sigma_i$ are the Pauli matrices ordered $X,Y,Z$. The output is useful for universal quantum teleportation if there are local unitaries $U,V$ and a real $t>1/3$ such that $T((U\otimes V)\rho_f(U\otimes V)^\dagger)=-tI_3$. In the paper’s optimal protocol this corresponds to maximal average fidelity greater than $2/3$ and zero fidelity deviation.
