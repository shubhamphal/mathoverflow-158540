module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected

/-!
# Classification of Compact Matrix Groups Between Local Unitaries and Full Unitaries

On MathOverflow (`https://mathoverflow.net/questions/158540`, February 24, 2014),
Nathaniel Johnston considers the local unitary group
`U(d_1) ⊗ U(d_2) ⊗ ... ⊗ U(d_p)` acting on `ℂ^{d_1} ⊗ ℂ^{d_2} ⊗ ... ⊗ ℂ^{d_p}` and asks
whether every compact overgroup `G` is obtained by grouping subsets of tensor factors into
merged unitary blocks and adjoining swap operators between blocks of equal dimension, noting
that for `p = 2` this holds by Li and Tsing (1990) and Djokovic and Li (1994), and highlighting
the tripartite case `p = 3`.

We resolve the problem completely for all `p >= 0`, all dimension tuples `d = (d_1, ..., d_p)`
with `d_i >= 1`, and all compact subgroups `G <= GL(ℂ^{d_1} ⊗ ... ⊗ ℂ^{d_p})` (both connected
and disconnected):

1. **Automatic unitarity & Cartan-von Neumann.** Every compact overgroup `G <= GL(V)` of `LU(d)`
   lies in `U(V)`, and every closed `G <= U(n)` has open path-connected normal finite-index
   identity component `G^0 = <exp(lieAlg G)>` with `G_1^0 <= G_2^0 <-> lieAlg G_1 <= lieAlg G_2`.
2. **Connected classification.** Connected compact overgroups correspond inclusion-preservingly
   to marked partitions `(P, b)` of `A(d) = {i : d_i >= 2}`, marking only qubit blocks `|B| >= 3`
   (unmarked `SU(V_B)`, odd marked `USp(V_B, J_2^{⊗ B})`, even marked `USO^+(V_B, J_2^{⊗ B})`).
3. **Disconnected classification.** `N_{U(V)}(G^0(mp)) / G^0(mp) ~= (ZMod 2)^{mp.evenBilBlocks}
   ⋊ BlockAut mp`, giving a finite bijection with pairs `(mp, H)`, `H <= ComponentGroup mp`.
4. **Threshold, EGF, and small-`p` censuses.** Every compact overgroup is partition-permutation
   iff `|{i : d_i = 2}| <= 2` (disproving MathOverflow 158540 for `>= 3` qubits), with exact
   swap-generation criterion, EGF, and bipartite, tripartite, and four-qubit classifications.
-/

@[expose] public section

namespace Mathoverflow158540

open scoped Matrix Finset
open Complex (I I_sq conj_I conj_re ofReal_re ofReal_im exp_mul_I real_smul normSq ofReal_eq_zero
 exp_sum ofReal_mul ofReal_pow ofReal_one ofReal_zero ofReal_eq_one ofReal_ne_zero re_sum add_re
 mul_re mul_im neg_re continuous_exp arg)
open Matrix (of diagonal reindex one_apply_eq of_apply conjTranspose_apply conjTranspose_mul
 conjTranspose_smul transpose_sub diagonal_apply_ne det_conjTranspose det_transpose reindex_apply
 submatrix_apply trace trace_add trace_sub trace_smul trace_one trace_zero trace_mul_comm
 GeneralLinearGroup unitaryGroup det_smul mulVec vecMulVec mulVec_sub mulVec_neg toLin')
open Finset (univ mem_filter mem_erase mem_inter mem_sdiff mem_range mem_sort mem_product
 sum_sub_distrib sum_ite_eq' prod_eq_single card_eq_zero subset_univ nonempty_iff_ne_empty
 length_sort card_powersetCard subset_insert erase_subset sdiff_subset pair_comm sum_pair
 sum_singleton prod_singleton prod_bij union_subset inter_eq_left inter_subset_right
 disjoint_singleton disjoint_filter)
open Function (update update_self update_idem update_comm comp_apply)
open Subgroup (closure_mono closure_eq zpowers zpowers_le)
open Submodule (span mem_span_singleton mem_span_singleton_self mem_sup mem_sup_left iSup_induction)
open Equiv (Perm swap swap_apply_def apply_symm_apply trans_apply symm_trans_apply swap_apply_self)
open NormedSpace (exp map_exp)
open Fintype (card_pi card sum_equiv card_ne_zero card_coe)
open Real (sqrt sq_sqrt pi sqrt_sq)
open Nat (factorial not_odd_iff_even choose)
open Equiv.Perm (sign sign_swap)
open MeasureTheory (Measure Integrable integral_finsetSum integrable_finsetSum integral_congr_ae
 integral_const_mul integral_mul_const)
open Module (finrank finrank_prod finrank_self finrank_pi_fintype)
open Filter (Tendsto atTop)
open Metric (ball sphere tendsto_atTop)
open PowerSeries (coeff constantCoeff HasSubst coeff_mk)
open LinearMap (ker range coe_mk)
open Fin (succ_ne_zero)
private abbrev CC:=ℂ
private abbrev RR:=ℝ
private alias cH:=Classical.choose
private alias cQ:=Classical.choose_spec
private alias sG2:=Matrix.single_apply
private alias uQ:=Function.update_eq_self
private alias uD:=update_idem
private abbrev fJ:=@Function.Injective
private abbrev DE:=DecidableEq
private abbrev FT:=Fintype
private alias pR:=Finset.prod_const
private alias sK3:=Finset.sum_const
private alias sF2:=sum_sub_distrib
private alias fU:=Finset.mul_sum
private alias uF:=Finset.sum_mul
private alias sC3:=Finset.sum_comm
private alias mH:=Finset.mem_insert_self
private alias mJ2:=Finset.mem_insert_of_mem
private alias mW:=Finset.mem_union
private alias mY:=Finset.mem_symmDiff
private alias cQ2:=Finset.card_sdiff_of_subset
private alias cR:=Finset.card_pair
private alias nE2:=Finset.notMem_empty
private alias pK2:=Finset.prod_coe_sort
private alias dA:=Matrix.diagonal_apply
private alias dE:=Matrix.diagonal_apply_eq
private alias dN2:=diagonal_apply_ne
private alias xD:=Matrix.exp_diagonal
private alias uA:=Matrix.sum_apply
private alias dG2:=Matrix.diag_apply
private alias rA:=Matrix.reindex_apply
private alias bA2:=Matrix.submatrix_apply
private alias jJ:=Matrix.conjTranspose_conjTranspose
private alias jB:=Matrix.conjTranspose_sub
private alias jO:=Matrix.conjTranspose_one
private alias tO:=Matrix.transpose_one
private alias tS:=Matrix.transpose_smul
private alias tD:=Matrix.transpose_add
private alias sX2:=Matrix.smul_mul
private alias xS2:=Matrix.mul_smul
private alias vV:=Matrix.mulVec_mulVec
private alias oV:=Matrix.one_mulVec
private alias aV:=Matrix.add_mulVec
private alias sV2:=Matrix.smul_mulVec
private alias mN2:=Matrix.mul_neg
private alias nM2:=Matrix.neg_mul
private alias dR:=Matrix.det_reindex_self
private alias dS:=dotProduct_smul
private abbrev eV:=Perm
private alias wS:=Equiv.swap_mul_self
private abbrev fG:=@finCongr
private alias fG2:=finCongr_apply
private alias jR:=Complex.conj_ofReal
private alias qP:=Complex.normSq_pos
private alias xK:=NormedSpace.exp_continuous
private alias sL2:=Submodule.span_singleton_le_iff_mem
private alias eJ:=Submodule.equivMapOfInjective
private alias mZ3:=Subgroup.mem_zpowers
private alias gB:=Subgroup.mem_bot
private alias fV2:=Filter.Eventually.of_forall
private alias aH:=AddHom.coe_mk
private alias nU:=nsmul_eq_mul
private alias fS:=continuous_finsetSum
private alias fP:=continuous_finsetProd
private alias lT:=le_antisymm
private alias nO:=one_ne_zero
private alias mG:=Finset.mem_singleton_self
private alias cJ2:=Finset.card_image_of_injective
private alias cJ3:=Finset.card_union_of_disjoint
private alias sL3:=Finset.single_le_sum
private alias pF2:=Finset.prod_filter_mul_prod_filter_not
private alias rG:=Finset.sum_range_succ
private alias uL2:=Finset.mem_union_left
private alias uR2:=Finset.mem_union_right
private alias sJ2:=Finset.singleton_injective
private alias cK2:=Finset.card_le_card
private alias qB:=Finset.empty_subset
private alias fB:=Finset.filter_subset
private alias iG:=Finset.mem_image_of_mem
private alias nR3:=Finset.notMem_erase
private alias eI2:=Finset.erase_insert
private alias nP2:=Finset.not_nonempty_iff_eq_empty
private alias dR2:=Finset.disjoint_singleton_right
private alias eF:=Equiv.congr_fun
private alias nA:=Complex.norm_mul_exp_arg_mul_I
private alias rC:=Complex.continuous_ofReal
private alias qN:=Complex.normSq_nonneg
private alias rU:=Complex.ofReal_sum
private alias jK:=Complex.conj_mul'
private alias kC:=Fintype.card_congr
private alias sU:=smul_mul_assoc
private alias mS2:=mul_smul_comm
private alias bE2:=sub_eq_add_neg
private alias rX:=mul_right_cancel₀
private alias iV:=inv_mul_cancel₀
private alias tZ:=two_ne_zero
private alias nL:=eq_neg_of_add_eq_zero_left
private alias nR:=eq_neg_of_add_eq_zero_right
private alias iR2:=inv_eq_of_mul_eq_one_right
private alias iL2:=inv_eq_of_mul_eq_one_left
private alias cD2:=Matrix.diagonal_conjTranspose
private alias dG:=Matrix.diagonal_mul_diagonal
private alias sB:=Submodule.mem_bot
private alias fE2:=Finset.ext
private alias xE:=Matrix.ext
private alias pE2:=Prod.ext
private alias cL:=Finset.card_le_univ
private alias sZ2:=star_zero
private alias sM3:=star_mul'
private alias sV:=star_trivial
private alias uW:=Units.val_mul
private abbrev MX:=Matrix
private abbrev SG:=Subgroup
private abbrev SM:=Submodule
private abbrev uV:=@univ
private alias oL:=Or.inl
private alias oR:=Or.inr
private alias fX:=Fin.ext
private alias fX2:=Fin.ext_iff
private alias fU2:=Fin.sum_univ_two
private alias eX:=Equiv.ext
private alias uX:=Units.ext
private alias cK:=continuous_const
private alias cI:=continuous_id
private alias cP:=continuous_pi
private alias cY:=continuous_apply
private alias cV:=continuous_subtype_val
private alias qO:=OneMemClass.one_mem
private alias mM:=Submonoid.mul_mem
private alias pJ:=Nat.pow_right_injective
private alias kJ:=Complex.mul_conj
private alias nS:=Complex.normSq_eq_norm_sq
private alias nI:=Complex.norm_exp_ofReal_mul_I
private alias sL:=SetLike.coe_injective
private alias zO:=zpow_one
private alias mO:=Matrix.mul_one
private alias oM2:=Matrix.one_mul
private alias mZ:=Matrix.mul_zero
private alias zM:=Matrix.zero_mul
private alias jM:=conjTranspose_mul
private alias jS:=conjTranspose_smul
private alias jA:=Matrix.conjTranspose_add
private alias tM:=Matrix.transpose_mul
private alias dM:=Matrix.det_mul
private alias dO:=Matrix.det_one
private alias dD:=Matrix.det_diagonal
private alias cN:=Finset.card_insert_of_notMem
private alias cS:=Finset.card_singleton
private alias cU:=Finset.card_univ
private alias kB:=Finset.card_bij
private alias cD:=Finset.card_erase_of_mem
private alias uT:=Fintype.sum_prod_type
private alias pS:=Fintype.prod_sum
private alias kF:=Fintype.card_fin
private alias wL:=Equiv.swap_apply_left
private alias wR:=Equiv.swap_apply_right
private alias wN:=Equiv.swap_apply_of_ne_of_ne
private alias aS:=apply_symm_apply
private alias sA:=Equiv.symm_apply_apply
private alias rS:=real_smul
private alias iZ:=Complex.I_ne_zero
private alias eP:=Complex.exp_add
private alias uR:=Submodule.mem_sup_right
private alias iM:=Submodule.mem_iSup_of_mem
private alias mI:=Finset.mem_image
private alias vA:=Matrix.vecMulVec_apply
private abbrev FS:=Finset
private abbrev MG:=GeneralLinearGroup
private abbrev UG:=unitaryGroup
private alias bK:=Classical.byContradiction
private alias fE:=False.elim
private alias sX:=Subtype.ext
private alias cF:=congrFun
private alias kA:=congrArg
private alias xJ:=absurd
private alias nY:=Ne.symm
private alias xC2:=mul_comm
private alias aX:=mul_assoc
private alias xO:=mul_one
private alias oX:=one_mul
private alias xZ2:=mul_zero
private alias zX:=zero_mul
private alias vC:=inv_mul_cancel
private alias gD:=neg_add
private alias iR3:=mul_inv_rev
private alias rD2:=Matrix.trace_diagonal
private alias mJ:=Matrix.mul_nonsing_inv
private alias jN:=Matrix.nonsing_inv_mul
private alias cM2:=Finset.card_nsmul_le_sum
private alias eO:=Equiv.ofBijective
private alias lR2:=Subgroup.le_topologicalClosure
private alias zR:=zero_add
private alias oN2:=neg_one_smul
private alias lS:=le_sup_left
private alias sS2:=smul_smul
private alias oS:=one_smul
private alias zS2:=zero_smul
private alias gS:=smul_neg
private alias sZ4:=smul_zero
private alias xD2:=mul_add
private alias dX:=add_mul
private alias xB:=mul_sub
private alias bX:=sub_mul
private alias bS2:=sub_self
private alias bZ:=sub_zero
private alias dZ:=add_zero
private alias gN:=neg_neg
private alias tA2:=true_and
private alias nG:=norm_nonneg
private alias lL:=lt_of_lt_of_le
private alias dT2:=of_decide_eq_true
private alias dT3:=decide_eq_true
private alias dF2:=decide_eq_false
private alias bF2:=Bool.false_eq_true
private alias aM:=Algebra.algebraMap_eq_smul_one
private abbrev CN:=@Continuous
private abbrev PC:=@IsPathConnected
private abbrev IC:=@IsConnected
private abbrev IK:=@IsCompact
private abbrev JI:=@JoinedIn
private abbrev DJ:=@Disjoint
private abbrev SS:=Subsingleton
private abbrev SF:=@HasStrictFDerivAt
private alias mA:=Matrix.mul_assoc
private alias uJ:=Matrix.mem_unitaryGroup_iff'
private alias mU:=Finset.mem_univ
private alias mF:=mem_filter
private alias nM:=Finset.ne_of_mem_erase
private alias oM:=Finset.mem_of_mem_erase
private alias mB:=Finset.mem_biUnion
private alias mS:=Finset.mem_singleton
private alias mN:=Finset.mem_insert
private alias mP:=Finset.mem_powerset
private alias sC:=Finset.sum_congr
private alias pC:=Finset.prod_congr
private alias sZ:=Finset.sum_eq_zero
private alias pO:=Finset.prod_eq_one
private alias pY:=Finset.prod_eq_zero
private alias sG:=Finset.sum_eq_single
private alias mQ:=Finset.mul_prod_erase
private alias aQ:=Finset.add_sum_erase
private alias pM:=Finset.prod_mul_distrib
private alias sD:=Finset.sum_add_distrib
private alias oE:=one_apply_eq
private alias oN:=Matrix.one_apply_ne
private alias cT:=Matrix.conjTranspose_apply
private alias tA:=Matrix.transpose_apply
private alias sT:=Matrix.star_eq_conjTranspose
private alias fA:=Matrix.of_apply
private alias qM:=smul_eq_mul
private alias uS:=update_self
private alias uN:=Function.update_of_ne
private alias iP:=if_pos
private alias iN:=if_neg
private alias dP:=dif_pos
private alias dN:=dif_neg
private alias rD:=RCLike.star_def
private alias sA2:=Finset.Subset.antisymm
private alias mN3:=mul_ne_zero
private alias sK2:=SetLike.mem_coe
private alias pI2:=Pi.star_apply
private alias mP2:=mul_eq_zero_of_right
private alias mH2:=MonoidHom.map_closure
private alias eS2:=Finset.exists_subset_card_eq
private alias qS2:=Finset.eq_of_subset_of_card_le
private alias xM2:=Finset.exists_mem_notMem_of_card_lt_card
private alias iM2:=Finset.insert_comm
private alias bV2:=Matrix.sub_mulVec
private alias iU3:=Set.mem_iUnion
private alias uC2:=Units.continuous_val
private alias kX2:=Complex.ext
private alias nX0:=NormedSpace.exp_zero
private alias cX0:=Complex.exp_zero
private alias cX2:=Complex.exp_eq_exp_ℂ
private alias sC4:=Subgroup.subset_closure
private alias cL3:=Subgroup.closure_le
private alias mA2:=Matrix.one_apply
private alias mP3:=Matrix.mul_apply
private alias sA3:=Matrix.smul_apply
private alias aA2:=Matrix.add_apply
private alias nA2:=Matrix.neg_apply
private alias zA2:=Matrix.zero_apply
private alias iE3:=Finset.insert_erase
private alias eN3:=Finset.exists_mem_ne
private alias rL3:=Or.resolve_left
private alias rR3:=Or.resolve_right
private alias xU2:=Matrix.exp_units_conj
private alias dM2:=Matrix.dotProduct_mulVec
private alias mI3:=mul_inv_cancel₀
private alias bA3:=Matrix.sub_apply
private alias ⟨F1,F2⟩:=mF
private alias ⟨J1,J2⟩:=uJ
private alias ⟨yU,U2⟩:=Matrix.mem_unitaryGroup_iff
private alias ⟨S1,S2⟩:=mS
private alias ⟨_,wE⟩:=mem_erase
private alias ⟨N1,_⟩:=mN
private alias ⟨K1,K2⟩:=mem_inter
private alias ⟨yP2,wP⟩:=mP
private alias ⟨I1,I2⟩:=mI
private alias ⟨yB,wB⟩:=mB
private alias ⟨D1,D2⟩:=Finset.disjoint_left
private alias ⟨_,Z2⟩:=Nat.cast_ne_zero
private alias ⟨yM,_⟩:=mul_eq_zero
private alias ⟨V1,_⟩:=Function.ne_iff
private alias ⟨C1,C2⟩:=Finset.mem_powersetCard
private alias ⟨yD2,wD2⟩:=mem_sdiff
private alias ⟨yC2,wC2⟩:=Finset.card_pos
private alias ⟨yZ3,wZ3⟩:=sub_eq_zero
private alias ⟨_,eM3⟩:=Finset.eq_empty_iff_forall_notMem
private alias ⟨_,sU3⟩:=Finset.singleton_subset_iff
private alias ⟨nN3,_⟩:=Classical.not_not
private alias ⟨_,kN3⟩:=Subtype.coe_ne_coe
private alias ⟨pN2,pN3⟩:=Finset.prod_ne_zero_iff
private alias ⟨yT2,_⟩:=Finset.card_eq_two
private alias ⟨yO3,wO3⟩:=Finset.card_eq_one

open scoped Matrix ComplexOrder
/-- Product index type `∀ j, Fin (d j)`. -/
abbrev TensorIdx {p : ℕ} (d : Fin p → ℕ) : Type :=
  (i : Fin p) → Fin (d i)
/-- Block index type `∀ j : B, Fin (d j)`. -/
abbrev BlockIdx {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) : Type :=
  (i : B) → Fin (d i.1)
/-- Subsystem dimension `∏ j ∈ B, d j`. -/
def blockDim {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) : ℕ :=
  ∏ i ∈ B, d i
def tensorProd {p : ℕ} {d : Fin p → ℕ} (A : (i : Fin p) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :Matrix
 (TensorIdx d) (TensorIdx d) ℂ :=fun x y=>∏ i:Fin p,A i (x i) (y i)
def partTensor {p : ℕ} {d : Fin p → ℕ} (P : Finset (Finset (Fin p)))
 (M : (B : P) → Matrix (BlockIdx d B.1) (BlockIdx d B.1) ℂ) :
 Matrix (TensorIdx d) (TensorIdx d) ℂ :=
 fun x y=>∏ B:P,M B (fun i=>x i.1) (fun i=>y i.1)
open Mathoverflow158540 renaming TensorIdx -> zA, BlockIdx -> zB, blockDim -> zC, tensorProd -> zD,
 partTensor -> zE
private abbrev yP:=@zE
lemma tensorProd_one {p : ℕ} (d : Fin p → ℕ) :
 tensorProd (fun i:Fin p=>(1:Matrix (Fin (d i)) (Fin (d i)) ℂ))=1:=by
 ext x y;by_cases h:x=y
 · subst h;simp[tensorProd]
 · obtain⟨i,a⟩:=V1 h;rw[oN h];exact pY (mU i) (oN a)
lemma tensorProd_mul {p : ℕ} {d : Fin p → ℕ}
 (A B : (i : Fin p) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
 tensorProd A*tensorProd B=tensorProd (fun i=>A i*B i):=by
 ext x y;simp only[mP3,tensorProd,<-pM];exact(pS fun i k=>A i (x i) k*B i k (y i)).symm
private lemma eu {p} {d : Fin p → ℕ} (A : (i : Fin p) → MX (Fin (d i)) (Fin (d i)) CC) : star
 (zD A)=zD (fun i=>star (A i)) := xE fun x y=>star_prod uV fun i=>A i (y i) (x i)
private lemma bv {p} {d : Fin p → ℕ} {U : (i : Fin p) → MX (Fin (d i)) (Fin (d i)) CC}
 (a : ∀ i, U i ∈ UG (Fin (d i)) CC) :
 zD U∈UG (zA d) CC:=by
 rw[uJ,eu,tensorProd_mul];simpa[fun i=>J1 (a i)] using tensorProd_one d
lemma units_inv_eq_of_left_inv {n : Type*} [Fintype n] [DecidableEq n]
 {g : GeneralLinearGroup n ℂ} {B : Matrix n n ℂ} (h : B * g.1 = 1) :
 g⁻¹.1=B:=by
 have a:g.1*g⁻¹.1=1:=g.val_inv
 calc
  g⁻¹.1=(B*g.1)*g⁻¹.1:=by rw[h,oX]
  _=B*(g.1*g⁻¹.1):=by rw[aX]
  _=B:=by rw[a,xO]
private alias uI2:=units_inv_eq_of_left_inv
/-- Local unitary subgroup `LU(d)` of `GL`. -/
def localUnitaryGroup {p : ℕ} (d : Fin p → ℕ) :
    Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) where
  carrier := {g | ∃ U : (i : Fin p) → Matrix (Fin (d i)) (Fin (d i)) ℂ,
    (∀ i : Fin p, U i ∈ unitaryGroup (Fin (d i)) ℂ) ∧ g.1 = tensorProd U}
  one_mem' := ⟨fun _ => 1, fun _ => OneMemClass.one_mem _, (tensorProd_one d).symm⟩
  mul_mem' := fun ⟨U, hU, hgU⟩ ⟨V, hV, hgV⟩ =>
    ⟨fun i => U i * V i, fun i => Submonoid.mul_mem _ (hU i) (hV i),
      (congrArg₂ (· * ·) hgU hgV).trans (tensorProd_mul U V)⟩
  inv_mem' := fun ⟨U, hU, hgU⟩ =>
    ⟨fun i => star (U i),
      fun i => Matrix.mem_unitaryGroup_iff.mpr
        ((star_star (U i)).symm ▸ Matrix.mem_unitaryGroup_iff'.mp (hU i)),
      units_inv_eq_of_left_inv
        ((congrArg (tensorProd (fun i => star (U i)) * ·) hgU).trans
          ((tensorProd_mul (fun i => star (U i)) U).trans
            ((congrArg tensorProd (funext fun i =>
              Matrix.mem_unitaryGroup_iff'.mp (hU i))).trans (tensorProd_one d))))⟩
/-- Compact subgroup of `GL` containing `LU(d)`. -/
def IsCompactOvergroup {p : ℕ} (d : Fin p → ℕ)
    (G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ)) : Prop :=
  IsCompact (G : Set (GeneralLinearGroup (TensorIdx d) ℂ)) ∧ localUnitaryGroup d ≤ G
/-- Active tensor factors `{j | 2 ≤ d j}`. -/
def activeFactors {p : ℕ} (d : Fin p → ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i => 2 ≤ d i
/-- Qubit tensor factors `{j | d j = 2}`. -/
def qubitFactors {p : ℕ} (d : Fin p → ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i => d i = 2
/-- Qudit tensor factors `{j | 3 ≤ d j}`. -/
def quditFactors {p : ℕ} (d : Fin p → ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i => 3 ≤ d i
/-- Partition into nonempty disjoint blocks. -/
def IsSetPartition {p : ℕ} (A : Finset (Fin p)) (P : Finset (Finset (Fin p))) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
    (P : Set (Finset (Fin p))).PairwiseDisjoint id ∧
    P.biUnion id = A
/-- Active partition with marked qubit blocks. -/
structure MarkedPartition {p : ℕ} (d : Fin p → ℕ) where
  blocks : Finset (Finset (Fin p))
  isPartition : IsSetPartition (activeFactors d) blocks
  bilBlocks : Finset (Finset (Fin p))
  bil_subset : bilBlocks ⊆ blocks
  bil_valid : ∀ B ∈ bilBlocks, 3 ≤ B.card ∧ ∀ i ∈ B, d i = 2
lemma MarkedPartition.ext {p : ℕ} {d : Fin p → ℕ} {m₁ m₂ : MarkedPartition d}
 (h1 : m₁.blocks = m₂.blocks) (h2 : m₁.bilBlocks = m₂.bilBlocks) :m₁=m₂:=by
 cases m₁;cases m₂;cases h1;cases h2;rfl
private alias mX2:=MarkedPartition.ext
def MarkedPartition.evenBilBlocks {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
 Finset (Finset (Fin p)) :=
 mp.bilBlocks.filter fun B=>Even B.card
/-- Tensor-power symplectic bilinear form on `B`. -/
def blockSympJ {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) :
    Matrix (BlockIdx d B) (BlockIdx d B) ℂ :=
  fun u v =>
    ∏ i : B,
      if (u i).1 = 0 ∧ (v i).1 = 1 then (1 : ℂ)
      else if (u i).1 = 1 ∧ (v i).1 = 0 then (-1 : ℂ)
      else 0
def blockBilinearUnitarySet {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) :
    Set (Matrix (BlockIdx d B) (BlockIdx d B) ℂ) :=
  {U | U ∈ unitaryGroup (BlockIdx d B) ℂ ∧
    U.transpose * blockSympJ d B * U = blockSympJ d B}
def blockFactorSet {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) (b : Bool) :
    Set (Matrix (BlockIdx d B) (BlockIdx d B) ℂ) :=
  if b then
    if Odd B.card then
      blockBilinearUnitarySet d B
    else
      {U | U ∈ blockBilinearUnitarySet d B ∧ U.det = 1}
  else
    {U | U ∈ unitaryGroup (BlockIdx d B) ℂ ∧ U.det = 1}
/-- Real dimension of the simple block factor. -/
def blockLieDim {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) (b : Bool) : ℕ :=
  if b then
    if Odd B.card then
      2 ^ (B.card - 1) * (2 ^ B.card + 1)
    else
      2 ^ (B.card - 1) * (2 ^ B.card - 1)
  else
    blockDim d B ^ 2 - 1
def blockReflPerm {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) :Perm (BlockIdx d B) :=if h:∀ i:B,1≤d
 i.1 then
  swap (fun i:B=>(⟨0,h i⟩:Fin (d i.1)))
   (fun i:B=>(⟨d i.1-1,Nat.sub_lt (h i) Nat.one_pos⟩:Fin (d i.1)))
 else Equiv.refl (BlockIdx d B)
open Mathoverflow158540 renaming localUnitaryGroup -> zF, IsCompactOvergroup -> zG, activeFactors ->
 zH, qubitFactors -> zJ, quditFactors -> zK, IsSetPartition -> zL, MarkedPartition -> zN, blockSympJ
 -> zP, blockBilinearUnitarySet -> zQ, blockFactorSet -> zS, blockLieDim -> zT, blockReflPerm -> zU
private def ao {p : ℕ} (d : Fin p → ℕ) (B : FS (Fin p)) : MX (zB d B) (zB d B) CC := fun
 u v=>if u=zU d B v then 1 else 0
def listDim {p : ℕ} (d : Fin p → ℕ) :List (Fin p)→ℕ
 | []=>1
 | i :: l=>d i*listDim d l
def listTupleEquiv {p : ℕ} (d : Fin p → ℕ) :(l:List (Fin p))→((k:Fin l.length)→Fin (d (l.get
 k)))≃Fin (listDim d l)
 | [] =>
  {
   toFun:=fun _=>⟨0,Nat.zero_lt_one⟩
   invFun:=fun _ k=>Fin.elim0 k
   left_inv:=fun _=>funext fun k=>Fin.elim0 k
   right_inv:=fun⟨_,hr⟩=>Fin.ext (Nat.lt_one_iff.mp hr).symm}
 | i :: l =>
  (Fin.consEquiv (fun k:Fin (i :: l).length=>Fin (d ((i :: l).get k)))).symm.trans
   ((Equiv.prodCongr (Equiv.refl (Fin (d i))) (listTupleEquiv d l)).trans finProdFinEquiv)
open Mathoverflow158540 renaming listDim -> zV
private abbrev lE:=@listTupleEquiv
lemma listDim_eq_listProd {p : ℕ} (d : Fin p → ℕ) :∀ l:List (Fin p),listDim d l=(l.map d).prod
 | []=>rfl
 | a :: l=>congrArg (d a * ·) (listDim_eq_listProd d l)
lemma listProd_sort_eq_blockDim {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) :listDim d (B.sort (· ≤
 ·))=blockDim d B :=(listDim_eq_listProd d (B.sort (· ≤ ·))).trans
  (congrArg Multiset.prod (congrArg (Multiset.map d) (Finset.sort_eq B (· ≤ ·))))
lemma sort_get_eq_orderIso {p : ℕ} (B : Finset (Fin p)) (k : Fin (B.sort (· ≤ ·)).length)
 :((B.orderIsoOfFin rfl) (finCongr (length_sort (· ≤ ·)) k)).1 =
  (B.sort (· ≤ ·)).get k:=by
 let f:Fin (B.sort (· <= ·)).length->Fin p:=fun r =>
  ((B.orderIsoOfFin rfl) (fG (length_sort (· <= ·)) r)).1
 let g:Fin (B.sort (· <= ·)).length->Fin p:=(B.sort (· <= ·)).get
 have h:StrictMono f:=fun a b c=>(B.orderIsoOfFin rfl).strictMono c
 have i:StrictMono g:=by
  have o:(B.sort (· <= ·)).Pairwise (· <= ·):=B.pairwise_sort (· <= ·)
  have u:(B.sort (· <= ·)).Nodup:=B.sort_nodup (· <= ·)
  have q:(B.sort (· <= ·)).Pairwise (· < ·) :=List.Pairwise.imp₂ (fun{a b} c hne=>lt_of_le_of_ne c
   hne) o u
  exact List.pairwise_iff_get.mp q
 have l:Set.range f=Set.range g:=by
  ext x;simp only[f,g,Set.mem_range];constructor
  · rintro⟨r,rfl⟩
    have e:((B.orderIsoOfFin rfl) (fG (length_sort (· <= ·)) r)).1 ∈B.sort (· <= ·):=(mem_sort (· <=
     ·)).mpr (Subtype.prop _)
    exact List.mem_iff_get.mp e
  · rintro⟨r,rfl⟩;have e:(B.sort (· <= ·)).get r∈B :=(mem_sort (· <= ·)).mp (List.get_mem _ r)
    let j:=(B.orderIsoOfFin rfl).symm ⟨(B.sort (· <= ·)).get r,e⟩
    refine⟨(fG (length_sort (· <= ·))).symm j,?_⟩
    simp[j]
 exact cF ((StrictMono.range_inj h i).mp l) k
def blockIdxEquivFin {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) :BlockIdx d B≃Fin (blockDim d B)
 :=
 let l:=B.sort (· ≤ ·)
 let e:Fin l.length≃B :=
  (finCongr (length_sort (· ≤ ·))).trans (B.orderIsoOfFin rfl).toEquiv
 (Equiv.piCongrLeft' (fun i:B=>Fin (d i.1)) e.symm).trans ((Equiv.piCongrRight fun k:Fin l.length =>
   finCongr (congrArg d (sort_get_eq_orderIso B k))).trans
   ((listTupleEquiv d l).trans (finCongr (listProd_sort_eq_blockDim d B))))
def blockTransport {p : ℕ} (d : Fin p → ℕ) (B₁ B₂ : Finset (Fin p))
 (h : blockDim d B₁ = blockDim d B₂) :BlockIdx d B₁≃BlockIdx d B₂ :=
 (blockIdxEquivFin d B₁).trans ((finCongr h).trans (blockIdxEquivFin d B₂).symm)
lemma blockAut_inv_mem {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d} {σ : Perm mp.blocks}
 (hσ : ∀ B : mp.blocks, blockDim d (σ B).1 = blockDim d B.1 ∧ ((σ B).1 ∈ mp.bilBlocks ↔ B.1 ∈
  mp.bilBlocks))
 (B : mp.blocks) :
 blockDim d (σ⁻¹ B).1=blockDim d B.1 ∧((σ⁻¹ B).1∈mp.bilBlocks↔B.1∈mp.bilBlocks):=by
 have h:=hσ (σ⁻¹ B);have a:σ (σ⁻¹ B)=B:=aS σ B;rw[a] at h;exact⟨h.1.symm,h.2.symm⟩
/-- Shape- and mark-preserving block symmetries. -/
def BlockAut {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Subgroup (Equiv.Perm mp.blocks) where
  carrier := {σ | ∀ B : mp.blocks,
    blockDim d (σ B).1 = blockDim d B.1 ∧
    ((σ B).1 ∈ mp.bilBlocks ↔ B.1 ∈ mp.bilBlocks)}
  one_mem' _ := ⟨rfl, Iff.rfl⟩
  mul_mem' hσ hτ B :=
    ⟨(hσ _).1.trans (hτ B).1, (hσ _).2.trans (hτ B).2⟩
  inv_mem' hσ := blockAut_inv_mem hσ
open Mathoverflow158540 renaming blockIdxEquivFin -> zY, blockTransport -> zZ, BlockAut -> qA
private abbrev BA:=@qA
/-- Outer component group of `mp`. -/
structure ComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) where
  refl : mp.evenBilBlocks → ZMod 2
  perm : BlockAut mp
lemma ComponentGroup.ext {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d}
 {a b : ComponentGroup mp} (h₁ : a.refl = b.refl) (h₂ : a.perm = b.perm) :a=b:=by
 cases a;cases b;cases h₁;cases h₂;rfl
private alias cX:=ComponentGroup.ext
lemma evenBil_of_blockAut_inv {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d}
 (σ : BlockAut mp) (B : mp.evenBilBlocks) :
 (σ.1⁻¹ ⟨B.1,mp.bil_subset (mem_filter.mp B.2).1⟩).1∈mp.evenBilBlocks:=by
 obtain⟨a,u⟩:=F1 B.2;let B':mp.blocks:=⟨B.1,mp.bil_subset a⟩;obtain⟨o,l⟩:=(BA mp).inv_mem σ.2 B'
 have e:(σ.1⁻¹ B').1∈mp.bilBlocks:=l.mpr a
 have q:blockDim d B.1=2 ^ #B.1 :=(pC rfl fun i c=>(mp.bil_valid B.1 a).2 i c).trans (by simp)
 have r:blockDim d (σ.1⁻¹ B').1=2^(σ.1⁻¹ B').1.card :=(pC rfl fun i c=>(mp.bil_valid _ e).2 i
  c).trans (by simp)
 have h:(σ.1⁻¹ B').1.card=#B.1 :=pJ (le_refl 2) (r.symm.trans (o.trans q));refine F2 ⟨e,?_⟩
 rwa [h]
def blockAutActRefl {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d}
 (σ : BlockAut mp) (η : mp.evenBilBlocks → ZMod 2) :mp.evenBilBlocks→ZMod 2 :=
 fun B=>η ⟨(σ.1⁻¹ ⟨B.1,mp.bil_subset (mem_filter.mp B.2).1⟩).1,evenBil_of_blockAut_inv σ B⟩
instance instGroupComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :Group
 (ComponentGroup mp) where
 one:=⟨0,1⟩
 mul c₁ c₂:=⟨c₁.refl+blockAutActRefl c₁.perm c₂.refl,c₁.perm*c₂.perm⟩
 inv c:=⟨blockAutActRefl c.perm⁻¹ (-c.refl),c.perm⁻¹⟩
 mul_assoc a b c :=ComponentGroup.ext (funext fun _=>add_assoc _ _ _) (mul_assoc a.perm b.perm
  c.perm)
 one_mul a:=ComponentGroup.ext (funext fun _=>zero_add _) (one_mul a.perm)
 mul_one a:=ComponentGroup.ext (funext fun _=>add_zero _) (mul_one a.perm)
 inv_mul_cancel a:=ComponentGroup.ext (funext fun _=>neg_add_cancel _) (inv_mul_cancel a.perm)
instance instDecidableEqMarkedPartition {p : ℕ} (d : Fin p → ℕ) :
 DecidableEq (MarkedPartition d) :=
 fun a b =>
  if h1:a.blocks=b.blocks then if h2:a.bilBlocks=b.bilBlocks then isTrue (MarkedPartition.ext h1 h2)
   else isFalse fun h=>h2 (congrArg MarkedPartition.bilBlocks h)
  else isFalse fun h=>h1 (congrArg MarkedPartition.blocks h)
instance instDecidableIsSetPartition {p : ℕ} (A : Finset (Fin p))
 (P : Finset (Finset (Fin p))) :Decidable (IsSetPartition A P) :=
 inferInstanceAs (Decidable ((∀ B∈P,B.Nonempty) ∧(∀ B∈P,∀ C∈P,B≠C→Disjoint B C) ∧P.biUnion id=A))
instance instFintypeMarkedPartition {p : ℕ} (d : Fin p → ℕ) :
 Fintype (MarkedPartition d) :=
 Fintype.ofEquiv {pair:Finset (Finset (Fin p))×Finset (Finset (Fin p)) //IsSetPartition
  (activeFactors d) pair.1 ∧pair.2⊆pair.1 ∧∀ B∈pair.2,3≤B.card∧∀ i∈B,d i=2}
  {
   toFun:=fun⟨⟨P,L⟩,hP,hL,hV⟩=>⟨P,hP,L,hL,hV⟩
   invFun:=fun mp=>⟨(mp.blocks,mp.bilBlocks),mp.isPartition,mp.bil_subset,mp.bil_valid⟩
   left_inv:=fun⟨⟨_,_⟩,_,_,_⟩=>rfl
   right_inv:=fun⟨_,_,_,_,_⟩=>rfl}
instance instDecidableEqBlockAut {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
 DecidableEq (BlockAut mp) :=
 Subtype.instDecidableEq
instance instFintypeBlockAut {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
 Fintype (BlockAut mp) :=
 Fintype.ofEquiv {σ:Perm mp.blocks // ∀ B:mp.blocks,blockDim d (σ B).1=blockDim d B.1 ∧((σ
  B).1∈mp.bilBlocks↔B.1∈mp.bilBlocks)}
  (Equiv.refl _)
instance instDecidableEqComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
 DecidableEq (ComponentGroup mp) :=
 fun a b =>
  if h1:a.refl=b.refl then if h2:a.perm=b.perm then isTrue (ComponentGroup.ext h1 h2) else
    isFalse fun h=>h2 (congrArg ComponentGroup.perm h)
  else isFalse fun h=>h1 (congrArg ComponentGroup.refl h)
instance instFintypeComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
 Fintype (ComponentGroup mp) :=
 Fintype.ofEquiv ((mp.evenBilBlocks→ZMod 2)×BlockAut mp) {
   toFun:=fun q=>⟨q.1,q.2⟩
   invFun:=fun c=>(c.refl,c.perm)
   left_inv:=fun⟨_,_⟩=>rfl
   right_inv:=fun⟨_,_⟩=>rfl}
lemma pairwiseDisjoint_unique_block {p : ℕ} {P : Finset (Finset (Fin p))}
 (hpd : (P : Set (Finset (Fin p))).PairwiseDisjoint id)
 {i : Fin p} (hex : ∃ B : P, i ∈ B.1) :∃! B∈P,i∈B:=by
 obtain⟨B0,a⟩:=hex;refine⟨B0.1,⟨B0.2,a⟩,fun C ⟨hCP,hiC⟩ => ?_⟩
 by_contra c;exact D1 (hpd hCP B0.2 c) hiC a
def partPermFun {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)} {P : Finset (Finset (Fin p))}
 (hP : IsSetPartition A P) (σ : Perm P)
 (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1)
 (x : TensorIdx d) :TensorIdx d :=
 fun i =>
  if h:∃ B:P,i∈B.1 then
   let hexu:=pairwiseDisjoint_unique_block hP.2.1 h
   let hspec:=Finset.choose_spec (fun B:Finset (Fin p)=>i∈B) P hexu
   let B:P:=⟨Finset.choose (fun B:Finset (Fin p)=>i∈B) P hexu,hspec.1⟩
   let hCB:blockDim d (σ⁻¹ B).1=blockDim d B.1 :=
    (hdim (σ⁻¹ B)).symm.trans (congrArg (fun D:P=>blockDim d D.1) (apply_symm_apply σ B))
   blockTransport d (σ⁻¹ B).1 B.1 hCB (fun j:(σ⁻¹ B).1=>x j.1) ⟨i,hspec.2⟩
  else x i
lemma partPermFun_restrict {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
 {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P) (σ : Perm P)
 (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1)
 (x : TensorIdx d) (B : P) :
 (fun i:B.1=>partPermFun hP σ hdim x i.1) = blockTransport d (σ⁻¹ B).1 B.1
   ((hdim (σ⁻¹ B)).symm.trans (congrArg (fun D:P=>blockDim d D.1) (apply_symm_apply σ B)))
   (fun j:(σ⁻¹ B).1=>x j.1):=by
 refine funext fun i => ?_
 have e:∃ B':P,i.1∈B'.1:=⟨B,i.2⟩;simp only[partPermFun,dP e]
 set c:=pairwiseDisjoint_unique_block hP.2.1 e
 set a:=Finset.choose_spec (fun B':FS (Fin p)=>i.1∈B') P c
 set Bsel:P:=⟨Finset.choose (fun B':FS (Fin p)=>i.1∈B') P c,a.1⟩
 have h:Bsel=B:=sX (by
  by_contra o;exact D1 (hP.2.1 a.1 B.2 o) a.2 i.2)
 have l:∀(D:P) (_:Bsel=D) (hiD:i.1∈D.1),blockTransport d (σ⁻¹ Bsel).1 Bsel.1
   ((hdim (σ⁻¹ Bsel)).symm.trans (kA (fun E:P=>blockDim d E.1) (aS σ Bsel)))
   (fun j:(σ⁻¹ Bsel).1=>x j.1) ⟨i.1,a.2⟩ =
  blockTransport d (σ⁻¹ D).1 D.1 ((hdim (σ⁻¹ D)).symm.trans (kA (fun E:P=>blockDim d E.1) (aS σ D)))
   (fun j:(σ⁻¹ D).1=>x j.1) ⟨i.1,hiD⟩:=by
  rintro _ rfl _;rfl
 exact l B h i.2
private alias pR2:=partPermFun_restrict
open Mathoverflow158540 renaming ComponentGroup -> qC, blockAutActRefl -> qD, partPermFun -> qE
private lemma cZ {p : ℕ} (d : Fin p → ℕ) (B1 B2 B3 : FS (Fin p))
 (a : zC d B1 = zC d B2) (c : zC d B2 = zC d B3)
 (u : zB d B1) :
 zZ d B2 B3 c (zZ d B1 B2 a u) =zZ d B1 B3 (a.trans c) u:=by
 simp[zZ]
lemma partPermFun_comp {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
 {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P) (σ τ : Perm P)
 (hσ : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1)
 (hτ : ∀ B : P, blockDim d (τ B).1 = blockDim d B.1)
 (x : TensorIdx d) :
 partPermFun hP σ hσ (partPermFun hP τ hτ x) =
  partPermFun hP (σ*τ) (fun B=>(hσ (τ B)).trans (hτ B)) x:=by
 refine funext fun i => ?_
 by_cases h:∃ B:P,i∈B.1
 · obtain⟨B,a⟩:=h;have c:=cF (pR2 hP σ hσ (partPermFun hP τ hτ x) B) ⟨i,a⟩
   have e:=pR2 hP τ hτ x (σ⁻¹ B)
   have l:=cF (pR2 hP (σ*τ) (fun D=>(hσ (τ D)).trans (hτ D)) x B) ⟨i,a⟩
   rw[c,e,cZ,l];rfl
 · simp only[partPermFun,dN h]
lemma partPermFun_one {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
 {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P)
 (h1 : ∀ B : P, blockDim d ((1 : Perm P) B).1 = blockDim d B.1) (x : TensorIdx d) :
 partPermFun hP 1 h1 x=x:=by
 refine funext fun i => ?_
 by_cases h:∃ B:P,i∈B.1
 · obtain⟨B,a⟩:=h;have c:=cF (pR2 hP 1 h1 x B) ⟨i,a⟩;rw[c]
   exact cF (sA (blockIdxEquivFin d B.1) (fun j:B.1=>x j.1)) ⟨i,a⟩
 · simp only[partPermFun,dN h]
lemma partPermFun_congr_perm {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
 {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P) {σ ρ : Perm P} (he : σ = ρ)
 (hσ : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1)
 (hρ : ∀ B : P, blockDim d (ρ B).1 = blockDim d B.1) (x : TensorIdx d) :
 partPermFun hP σ hσ x=partPermFun hP ρ hρ x:=by
 subst he;rfl
lemma partPermFun_inv_dim {p : ℕ} {d : Fin p → ℕ} {P : Finset (Finset (Fin p))}
 (σ : Perm P) (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) (B : P) :
 blockDim d (σ⁻¹ B).1=blockDim d B.1 :=
 (hdim (σ⁻¹ B)).symm.trans (congrArg (fun D:P=>blockDim d D.1) (apply_symm_apply σ B))
lemma partPermFun_left_inv {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
 {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P) (σ : Perm P)
 (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) (x : TensorIdx d) :
 partPermFun hP σ⁻¹ (partPermFun_inv_dim σ hdim) (partPermFun hP σ hdim x)=x :=
 (partPermFun_comp hP σ⁻¹ σ (partPermFun_inv_dim σ hdim) hdim x).trans
  ((partPermFun_congr_perm hP (inv_mul_cancel σ) _ (fun _=>rfl) x).trans (partPermFun_one hP (fun
   _=>rfl) x))
lemma partPermFun_right_inv {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
 {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P) (σ : Perm P)
 (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) (x : TensorIdx d) :
 partPermFun hP σ hdim (partPermFun hP σ⁻¹ (partPermFun_inv_dim σ hdim) x)=x :=
 (partPermFun_comp hP σ σ⁻¹ hdim (partPermFun_inv_dim σ hdim) x).trans
  ((partPermFun_congr_perm hP (mul_inv_cancel σ) _ (fun _=>rfl) x).trans (partPermFun_one hP (fun
   _=>rfl) x))
def partPermEquiv {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)} {P : Finset (Finset (Fin p))}
 (hP : IsSetPartition A P) (σ : Perm P)
 (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) :
 Perm (TensorIdx d) where
 toFun:=partPermFun hP σ hdim
 invFun:=partPermFun hP σ⁻¹ (partPermFun_inv_dim σ hdim)
 left_inv:=partPermFun_left_inv hP σ hdim
 right_inv:=partPermFun_right_inv hP σ hdim
lemma permMat_mul {n : Type*} [Fintype n] [DecidableEq n] (π ρ : Perm n) :(of fun x y:n=>if x=π y
 then (1:ℂ) else 0) *(of fun x y:n=>if x=ρ y then (1:ℂ) else 0) =
  of fun x y:n=>if x=(π*ρ) y then (1:ℂ) else 0:=by
 ext x y;simp only[mP3,fA,mul_ite,xO,xZ2,Perm.coe_mul,comp_apply];rw[sG (ρ y)]
 · exact iP rfl
 · intro k _ a;exact iN a
 · intro h;exact fE (h (mU _))
lemma permMat_one {n : Type*} [DecidableEq n] :
 (of fun x y:n=>if x=(1:Perm n) y then (1:ℂ) else 0)=1:=by
 ext x y;by_cases h:x=y
 · subst h;simp
 · simp[h,oN h]
def permToGL {p : ℕ} {d : Fin p → ℕ} (π : Perm (TensorIdx d)) :GeneralLinearGroup (TensorIdx d) ℂ
 where
 val:=of fun x y=>if x=π y then 1 else 0
 inv:=of fun x y=>if x=π⁻¹ y then 1 else 0
 val_inv:=(permMat_mul π π⁻¹).trans ((mul_inv_cancel π).symm▸permMat_one)
 inv_val:=(permMat_mul π⁻¹ π).trans ((inv_mul_cancel π).symm▸permMat_one)
lemma evenBilBlocks_pairwiseDisjoint {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d)
 :(mp.evenBilBlocks:Set (Finset (Fin p))).PairwiseDisjoint id :=fun _ hB _ hC hne =>
  mp.isPartition.2.1 (mp.bil_subset (mem_filter.mp hB).1) (mp.bil_subset (mem_filter.mp hC).1) hne
def reflPermFun {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d)
 (η : mp.evenBilBlocks → ZMod 2) (x : TensorIdx d) :TensorIdx d :=
 fun i =>
  if h:∃ B:mp.evenBilBlocks,i∈B.1 then
   let hexu:=pairwiseDisjoint_unique_block (evenBilBlocks_pairwiseDisjoint mp) h
   let hspec:=Finset.choose_spec (fun B:Finset (Fin p)=>i∈B) mp.evenBilBlocks hexu
   let B:mp.evenBilBlocks :=
    ⟨Finset.choose (fun B:Finset (Fin p)=>i∈B) mp.evenBilBlocks hexu,hspec.1⟩
   if η B=0 then x i
   else blockReflPerm d B.1 (fun j:B.1=>x j.1) ⟨i,hspec.2⟩
  else x i
open Mathoverflow158540 renaming partPermEquiv -> qF, permToGL -> qH, reflPermFun -> qJ
private lemma bT {p} {d : Fin p → ℕ} (mp : zN d)
 (a : mp.evenBilBlocks → ZMod 2) (x : zA d) (B : mp.evenBilBlocks) :
 (fun i:B.1=>qJ mp a x i.1) = if a B=0 then (fun i:B.1=>x i.1)
  else zU d B.1 (fun i:B.1=>x i.1):=by
 refine funext fun i => ?_
 have l:∃ B':mp.evenBilBlocks,i.1∈B'.1:=⟨B,i.2⟩;simp only[qJ,dP l]
 set e:=pairwiseDisjoint_unique_block (evenBilBlocks_pairwiseDisjoint mp) l
 set c:=Finset.choose_spec (fun B':FS (Fin p)=>i.1∈B') mp.evenBilBlocks e
 set Bsel:mp.evenBilBlocks :=⟨Finset.choose (fun B':FS (Fin p)=>i.1∈B') mp.evenBilBlocks e,c.1⟩
 have o:Bsel=B:=sX (by
  by_contra r;exact D1 (evenBilBlocks_pairwiseDisjoint mp c.1 B.2 r) c.2 i.2)
 have q:∀(D:mp.evenBilBlocks) (_:Bsel=D) (hiD:i.1∈D.1),(if a Bsel=0 then x i.1 else zU d
  Bsel.1 (fun j:Bsel.1=>x j.1) ⟨i.1,c.2⟩) =(if a D=0 then (fun j:D.1=>x j.1)
   else zU d D.1 (fun j:D.1=>x j.1)) ⟨i.1,hiD⟩:=by
  rintro _ rfl _
  by_cases hη:a Bsel=0<;>simp[hη]
 exact q B o i.2
lemma reflPermFun_involutive {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d)
 (η : mp.evenBilBlocks → ZMod 2) :Function.Involutive (reflPermFun mp η):=by
 intro x;refine funext fun i => ?_
 by_cases h:∃ B:mp.evenBilBlocks,i∈B.1
 · obtain⟨B,c⟩:=h;have l:=cF (bT mp η (reflPermFun mp η x) B) ⟨i,c⟩;have a:=bT mp η x B;rw[l]
   by_cases hη:η B=0
   · simp only[iP hη] at a ⊢;exact cF a ⟨i,c⟩
   · simp only[iN hη] at a ⊢;rw[a]
     have e:blockReflPerm d B.1 (blockReflPerm d B.1 (fun j:B.1=>x j.1)) =fun j:B.1=>x j.1:=by
      dsimp only[blockReflPerm]
      split_ifs<;>simp
     exact cF e ⟨i,c⟩
 · simp only[reflPermFun,dN h]
def reflPermEquiv {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d)
 (η : mp.evenBilBlocks → ZMod 2) :Perm (TensorIdx d) :=
 (reflPermFun_involutive mp η).toPerm (reflPermFun mp η)
/-- Unitary normalizer coset lift of `c`. -/
def componentElem {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) (c : ComponentGroup mp) :
    GeneralLinearGroup (TensorIdx d) ℂ :=
  permToGL (reflPermEquiv mp c.refl) *
    permToGL (partPermEquiv mp.isPartition c.perm.1 fun B => (c.perm.2 B).1)
/-- Connected compact overgroup for `mp`. -/
def connectedOvergroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) :=
  Subgroup.closure
    {g | ∃ (z : ℂ) (M : (B : mp.blocks) → Matrix (BlockIdx d B.1) (BlockIdx d B.1) ℂ),
      ‖z‖ = 1 ∧
      (∀ B : mp.blocks, M B ∈ blockFactorSet d B.1 (decide (B.1 ∈ mp.bilBlocks))) ∧
      g.1 = z • partTensor mp.blocks M}
/-- Complete overgroup invariant `(mp, H)`. -/
abbrev OvergroupDatum {p : ℕ} (d : Fin p → ℕ) : Type :=
  (mp : MarkedPartition d) × Subgroup (ComponentGroup mp)
open Mathoverflow158540 renaming reflPermEquiv -> qK, componentElem -> qL, connectedOvergroup -> qQ,
 OvergroupDatum -> qR
private abbrev OD:=@qR
/-- Compact overgroup generated by `(mp, H)`. -/
def classifiedOvergroup {p : ℕ} {d : Fin p → ℕ} (dat : OvergroupDatum d) :
    Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) :=
  connectedOvergroup dat.1 ⊔ Subgroup.closure (componentElem dat.1 '' (dat.2 : Set _))
/-- Unmarked block-factorized unitary subgroup. -/
def partitionUnitaryGroup {p : ℕ} (d : Fin p → ℕ) (P : Finset (Finset (Fin p))) :
    Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) :=
  Subgroup.closure
    {g | ∃ M : (B : P) → Matrix (BlockIdx d B.1) (BlockIdx d B.1) ℂ,
      (∀ B : P, M B ∈ unitaryGroup (BlockIdx d B.1) ℂ) ∧
      g.1 = partTensor P M}
/-- Block-unitary plus block-permutation group. -/
def IsPartitionPermOvergroup {p : ℕ} (d : Fin p → ℕ)
    (G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ)) : Prop :=
  ∃ (P : Finset (Finset (Fin p))) (hP : IsSetPartition Finset.univ P)
    (S : Set {σ : Equiv.Perm P // ∀ B : P, blockDim d (σ B).1 = blockDim d B.1}),
    G = partitionUnitaryGroup d P ⊔
      Subgroup.closure ((fun σ => permToGL (partPermEquiv hP σ.1 σ.2)) '' S)
open Mathoverflow158540 renaming classifiedOvergroup -> qS, partitionUnitaryGroup -> qT,
 IsPartitionPermOvergroup -> qU
private abbrev iP2:=@qU
/-- Block-unitary plus pairwise block-swap group. -/
def IsSwapGeneratedOvergroup {p : ℕ} (d : Fin p → ℕ)
    (G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ)) : Prop :=
  ∃ (P : Finset (Finset (Fin p))) (hP : IsSetPartition Finset.univ P)
    (S : Set {pair : P × P // blockDim d pair.1.1 = blockDim d pair.2.1}),
    G = partitionUnitaryGroup d P ⊔
      Subgroup.closure
        ((fun pair => permToGL (partPermEquiv hP (Equiv.swap pair.1.1 pair.1.2) fun B =>
          if h1 : B = pair.1.1 then
            h1 ▸ (congrArg (fun C : P => blockDim d C.1)
              (Equiv.swap_apply_left pair.1.1 pair.1.2)).trans pair.2.symm
          else if h2 : B = pair.1.2 then
            h2 ▸ (congrArg (fun C : P => blockDim d C.1)
              (Equiv.swap_apply_right pair.1.1 pair.1.2)).trans pair.2
          else
            congrArg (fun C : P => blockDim d C.1) (Equiv.swap_apply_of_ne_of_ne h1 h2))) '' S)
open Mathoverflow158540 renaming IsSwapGeneratedOvergroup -> qV
private abbrev iW:=@qV
/-- Dimension profile with only swap overgroups. -/
def IsSwapExhaustiveDimProfile {p : ℕ} (d : Fin p → ℕ) (P : Finset (Finset (Fin p))) : Prop :=
  (∀ m : ℕ, (P.filter fun B => blockDim d B = m).card ≤ 2) ∧
    ∀ m₁ m₂ : ℕ,
      2 ≤ (P.filter fun B => blockDim d B = m₁).card →
      2 ≤ (P.filter fun B => blockDim d B = m₂).card →
      m₁ = m₂
open Mathoverflow158540 renaming IsSwapExhaustiveDimProfile -> qW
private abbrev sE3:=@qW
/-- Bell number of partitions of `Fin s`. -/
def bellNumber : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 1), Nat.choose n k * bellNumber (n - k)
/-- Count of connected `r`-qubit overgroups. -/
def qubitConnectedCount : ℕ → ℕ
  | 0 => 1
  | q + 1 =>
    ∑ k ∈ Finset.range (q + 1),
      (if 2 ≤ k then 2 else 1) * Nat.choose q k * qubitConnectedCount (q - k)
/-- Count of connected `(r, s)` overgroups. -/
def connectedOvergroupCount : ℕ → ℕ → ℕ
  | q, 0 => qubitConnectedCount q
  | q, s + 1 =>
    ∑ a ∈ Finset.range (q + 1), ∑ b ∈ Finset.range (s + 1),
      Nat.choose q a * Nat.choose s b * connectedOvergroupCount (q - a) (s - b)
/-- EGF `exp(2*(exp X - 1) - X - X^2/2)` for qubits. -/
noncomputable def qubitConnectedEGF : PowerSeries ℚ :=
  PowerSeries.mk fun q => (qubitConnectedCount q : ℚ) / (Nat.factorial q : ℚ)
open Mathoverflow158540 renaming bellNumber -> qX, qubitConnectedCount -> qY,
 connectedOvergroupCount -> qZ, qubitConnectedEGF -> xA
private def ca (n : Type*) [FT n] [DE n] :Set (MX n n CC) := {X | Xᴴ = -X}
def matrixLieAlg (n : Type*) [Fintype n] [DecidableEq n] (S : Set (Matrix n n ℂ)) :
 Set (Matrix n n ℂ) :=
 {X | Xᴴ = -X∧∀ t:ℝ,exp ((t:ℂ)•X)∈S}
def glMatrixSet {n : Type*} [Fintype n] [DecidableEq n]
 (G : Subgroup (GeneralLinearGroup n ℂ)) :Set (Matrix n n ℂ) :=
 (fun g:GeneralLinearGroup n ℂ=>g.1) '' (G:Set (GeneralLinearGroup n ℂ))
open Mathoverflow158540 renaming matrixLieAlg -> xC, glMatrixSet -> xF
private abbrev gM:=@xF
def glIdentityComponent {n : Type*} [Fintype n] [DecidableEq n]
 (G : Subgroup (GeneralLinearGroup n ℂ)) :
 Set (GeneralLinearGroup n ℂ) :=
 connectedComponentIn (G:Set (GeneralLinearGroup n ℂ)) 1
open Mathoverflow158540 renaming glIdentityComponent -> xG
private lemma ew {p} {d : Fin p → ℕ} (w : ∀ i, 1 ≤ d i) {P : MX (zA d) (zA d) CC}
 (J : ∀ g ∈ zF d, g.1 * P = P * g.1) :∃ c:CC,P=c•1:=by
 have O:∀(j:Fin p) (W:MX (Fin (d j)) (Fin (d j)) CC),W∈UG (Fin (d j)) CC →
  let M:=zD fun i=>if h:i=j then h▸W else 1
  M*P=P*M:=fun j W V=>by
  let f:(i:Fin p)→MX (Fin (d i)) (Fin (d i)) CC:=fun i=>if h:i=j then h▸W else 1
  have o i:f i∈UG (Fin (d i)) CC:=by
   by_cases h:i=j;· subst h;simpa[f] using V
   · simp[f,h]
  have H:=bv o;let g:MG (zA d) CC :=
   ⟨zD f,(zD f)ᴴ,yU H,J1 H⟩
  exact J g ⟨f,o,rfl⟩
 have G:∀(j:Fin p) (f:Fin (d j)→Fin (d j)) (s:Fin (d j)→CC),Function.Involutive f→(∀ a,star (s a)*s
  a=1) →∀ x y,s (x j)*P (update x j (f (x j))) y =
   P x (update y j (f (y j)))*s (f (y j)):=fun j f s o Y x y=>by
  let W:MX (Fin (d j)) (Fin (d j)) CC:=of fun a b=>if b=f a then s a else 0
  have K:W∈UG _ CC:=J2 (xE fun a b=>by
   simp only[W,mP3,sT,cT,fA,mA2];rw[sG (f a) (fun k _ r=>by
    simp[show a≠f k from fun e=>r (e▸(o k).symm)]) (by simp)]
   by_cases A:a=b
   · subst A;simp only[o a,↓reduceIte];simpa only[rD] using Y (f a)
   · simp[o a,A,nY A])
  have D:=cF (cF (O j W K) x) y
  have U(u v:zA d):(zD fun i=>if h:i=j then h▸W else 1) u v =if v=update u j (f (u
   j)) then s (u j) else 0:=by
   simp only[zD,←mQ _ _ (mU j),W];by_cases F:v=update u j (f (u j))
   · simp only[F,uS,↓reduceDIte,fA,↓reduceIte];rw[pO fun i q=>by
      have l:=nM q;rw[dN l,uN l,oE],xO]
   · rw[iN F];by_cases E:v j=f (u j)
     · obtain⟨i,q⟩:=V1 F;have l:i≠j:=fun e=>q (by subst e;rwa [uS])
       exact mP2 _ (pY (wE ⟨l,mU i⟩) (by simp[l,oN fun e=>q (by simpa[l] using e.symm)]))
     · simp[E]
  simp only[mP3,U,ite_mul,zX,mul_ite,xZ2,sum_ite_eq',mU,↓reduceIte] at D
  have X v:(y=update v j (f (v j)))↔(v=update y j (f (y j))):=⟨fun e=>funext fun i=>by
    by_cases l:i=j
    · subst l;simpa[o (v i)] using kA f (cF e i).symm
    · simpa[l] using (cF e i).symm,
    fun e=>funext fun i=>by
     by_cases l:i=j
     · subst l;simp[e,o (y i)]
     · simp[e,l]⟩
  simp_rw[X] at D;simpa[o (y j)] using D
 let z:zA d:=fun i=>⟨0,w i⟩
 refine⟨P z z,xE fun x y => ?_⟩
 by_cases C:x=y
 · subst C;simp only[sA3,oE,qM,xO];suffices h:∀ k:ℕ,(∀ i:Fin p,k ≤ i.1→x i=⟨0,w i⟩)→P x x=P z z by
    exact h p fun i q=>fE (q.not_gt i.2)
   intro k;induction k generalizing x with
   | zero=>intro r;congr 1<;>exact funext fun i=>r i (Nat.zero_le _)
   | succ k ih =>
    intro r;by_cases N:k < p
    · let j:Fin p:=⟨k,N⟩;have e:=G j (swap (x j) ⟨0,w j⟩) (fun _=>1) (swap_apply_self _ _)
       (fun _=>by simp) x (update x j ⟨0,w j⟩)
      simp only[oX,xO,wL,wR,uS,uD,uQ] at e;exact e.symm.trans (ih _ fun i q=>by
       by_cases l:i=j
       · subst l;simp
       · rw[uN l];exact r i (by have:i.1≠k:=Fin.val_ne_of_ne l;omega))
    · exact ih x fun i q=>r i (by omega)
 · obtain⟨j,E⟩:=V1 C;have e:=G j id (fun a=>if a=x j then -1 else 1) (fun _=>rfl)
    (fun a=>by by_cases h:a=x j<;>simp[h]) x y
   simp only[id_eq,uQ,↓reduceIte,iN E.symm,xO,neg_one_mul] at e
   simp[oN C,(yM (by linear_combination -e:(2:CC)*P x y=0)).resolve_left tZ]
open scoped Matrix.Norms.Frobenius in
private lemma ex {n : Type*} [FT n] [DE n] (G : SG (MG n CC)) (D : IK (G : Set (MG n CC))) :
 ∃ P:MX n n CC,P.PosDef∧∀ g∈G,g.1ᴴ*P*g.1=P:=by
 let _:CompactSpace G:=isCompact_iff_compactSpace.mp D;let _:MeasurableSpace G:=borel G
 let _:BorelSpace G:=⟨rfl⟩;let μ:Measure G:=Measure.haarMeasure ⊤
 let F:G→MX n n CC:=fun g=>(g⁻¹.1.1)ᴴ*g⁻¹.1.1
 have A i j:CN fun g:G=>F g i j:=by
  have r:CN fun g:G=>g⁻¹.1.1 :=uC2.comp (cV.comp continuous_inv)
  exact fS _ fun k _ =>
   (continuous_star.comp ((cY i).comp ((cY k).comp r))).mul ((cY j).comp ((cY k).comp r))
 have e i j:Integrable (fun g:G=>F g i j) μ:=(A i j).integrable_of_hasCompactSupport
  (HasCompactSupport.of_compactSpace _)
 let P:MX n n CC:=of fun i j=>∫ g:G,F g i j ∂μ
 have l:P.IsHermitian:=xE fun i j=>by
  have u:star (∫ g:G,F g j i ∂μ)=∫ g:G,star (F g j i) ∂μ:=by
   simpa only[rD] using (integral_conj (μ:=μ) (f:=fun g:G=>F g j i)).symm
  simp only[P,cT,fA,u];refine integral_congr_ae (fV2 fun g => ?_)
  simpa only[cT] using cF (cF (show (F g)ᴴ=F g by
    simp[F,conjTranspose_mul]) i) j
 refine⟨P,Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨l,fun{v} hv => ?_⟩,fun h W => ?_⟩
 · let q:G→RR:=fun g=>∑ k,normSq ((g⁻¹.1.1.mulVec v) k)
   have H:CN (fun g:G=>(g⁻¹.1.1:MX n n CC)) :=uC2.comp (cV.comp continuous_inv)
   have M:CN q:=fS _ fun k _ =>
    Complex.continuous_normSq.comp (fS _ fun j _ =>
     ((cY j).comp ((cY k).comp H)).mul cK)
   have o(g:G):0<q g:=by
    have K:g⁻¹.1.1.mulVec v≠0:=fun c=>hv (by
     simpa[vV,g.1.mul_inv] using kA g.1.1.mulVec c)
    obtain⟨k,X⟩:=V1 K;exact lL (qP.mpr X) (sL3 (fun _ _=>qN _) (mU k))
   have N:Integrable q μ :=M.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
   have y:0<∫ g:G,q g ∂μ :=(MeasureTheory.integral_pos_iff_support_of_nonneg (fun g=>le_of_lt (o g))
    N).mpr
     (by
      rw[show Function.support q=Set.univ from Set.eq_univ_of_forall fun g=>(o g).ne']
      exact isOpen_univ.measure_pos μ Set.univ_nonempty)
   have E:(star v⬝ᵥP*ᵥv).re=∫ g:G,q g ∂μ:=by
    have U:star v⬝ᵥP*ᵥv=∫ g:G,(∑ i,∑ j,star (v i)*F g i j*v j) ∂μ:=by
     simp only[dotProduct,mulVec,P,fA,pI2,fU];have Y:∀ i,∑ j,star (v i)*((∫ g,F g i j ∂μ)*v j) =
      ∫ g,(∑ j,star (v i)*F g i j*v j) ∂μ:=fun i=>by
      rw[integral_finsetSum _ fun j _=>((e i j).const_mul _).mul_const _]
      exact sC rfl fun j _=>by rw[←aX,←integral_const_mul,←integral_mul_const]
     simp_rw[Y];exact(integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>((e i j).const_mul _).mul_const _).symm
    have V(g:G):(∑ i,∑ j,star (v i)*F g i j*v j)=(q g:CC):=by
     simp only[q,rU,←kJ,←rD,mulVec,dotProduct,F,mP3,cT,star_sum,sM3,fU,uF]
     rw[sC rfl fun i _=>sC3,sC3]
     exact sC rfl fun x _=>sC rfl fun i _ =>sC rfl fun j _=>by ring
    have z:star v⬝ᵥP*ᵥv=((∫ g:G,q g ∂μ:RR):CC) :=(U.trans (integral_congr_ae (fV2 V))).trans
     integral_ofReal
    rw[z,ofReal_re]
   have J:(star v⬝ᵥP*ᵥv).im=0:=by
    have O:star (star v⬝ᵥP*ᵥv)=star v⬝ᵥP*ᵥv:=by
     simp only[dotProduct,mulVec,pI2,star_sum,sM3,star_star,fU]
     rw[sC3];refine sC rfl fun i _ =>sC rfl fun j _ => ?_
     have:star (P j i)=P i j:=cF (cF l.eq i) j
     rw[this];ring
    have:=kA Complex.im O;simp[RCLike.star_def] at this;linarith
   exact Complex.pos_iff.mpr ⟨E▸y,J.symm⟩
 · let c:G:=⟨h,W⟩;ext i j;simp only[mP3,cT,P,fA,uF]
   have w:∑ b,∑ a,star (h.1 a i)*(∫ g,F g a b ∂μ)*h.1 b j =
    ∫ g,(∑ b,∑ a,star (h.1 a i)*F g a b*h.1 b j) ∂μ:=by
    rw[integral_finsetSum _ fun b _ =>
     integrable_finsetSum _ fun a _=>((e a b).const_mul _).mul_const _]
    refine sC rfl fun b _ => ?_
    rw[integral_finsetSum _ fun a _=>((e a b).const_mul _).mul_const _]
    exact sC rfl fun a _=>by rw[←integral_const_mul,←integral_mul_const]
   rw[w];have C:∀ g:G,(∑ b,∑ a,star (h.1 a i)*F g a b*h.1 b j)=F (c⁻¹*g) i j :=fun g=>by
     have:h.1ᴴ*F g*h.1=F (c⁻¹*g):=by
      dsimp only[F];have hv:((c⁻¹*g)⁻¹:G).1.1=g⁻¹.1.1*h.1:=by rw[iR3,inv_inv];rfl
      rw[hv,jM];simp only[mA]
     rw[←this];simp only[mP3,cT,uF,aX]
   simp_rw[C];exact MeasureTheory.integral_mul_left_eq_self (fun g=>F g i j) c⁻¹
/-- Every compact overgroup of `LU(d)` is unitary. -/
theorem automatic_unitarity {p : ℕ} {d : Fin p → ℕ} (hd : ∀ i, 1 ≤ d i)
    {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ)}
    (hG : IsCompactOvergroup d G) :
    (∀ g ∈ G, g.1 ∈ unitaryGroup (TensorIdx d) ℂ) ∧
      IsClosed (G : Set (GeneralLinearGroup (TensorIdx d) ℂ)) := by
 have J:Nonempty (zA d):=⟨fun i=>⟨0,hd i⟩⟩
 refine⟨?_,hG.1.isClosed⟩
 obtain⟨P,y,h⟩:=ex G hG.1;have A:∀ u∈zF d,u.1*P=P*u.1:=fun u q=>by
  have w:u.1∈UG (zA d) CC:=by
   obtain⟨U,D,E⟩:=q;exact E▸bv D
  calc
   u.1*P=u.1*(u.1ᴴ*P*u.1):=by rw[h u (hG.2 q)]
   _=(u.1*u.1ᴴ)*P*u.1:=by simp only[mA]
   _=P*u.1:=by
    have a:u.1*u.1ᴴ=1:=yU w;rw[a,oM2]
 obtain⟨c,e⟩:=ew hd A;have z:c≠0:=by
  intro C;rw[C,zS2] at e;let r:zA d:=fun i=>⟨0,hd i⟩
  have v:(Pi.single r (1:CC):zA d->CC)≠0:=fun H =>
   nO (by simpa only[Pi.single_eq_same,Pi.zero_apply] using cF H r)
  have l:=(Matrix.posDef_iff_dotProduct_mulVec.mp y).2 v;rw[e,Matrix.zero_mulVec,dotProduct_zero]
   at l
  exact lt_irrefl 0 l
 intro g F;have o:=h g F;rw[e,mS2,sU,mO] at o;have a:g.1ᴴ*g.1=1:=smul_right_injective _ z o
 exact J2 a
open scoped Matrix.Norms.Operator
private noncomputable def am {n : Type*} [FT n] (A : MX n n CC) :RR := sqrt (∑ i,∑ j,‖A i j‖ ^ 2)
private lemma c8 {n : Type*} [FT n] (A : MX n n CC) :
 am A = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A:=by
 rw[am,@Matrix.frobenius_norm_def n n CC _ _ _,Real.sqrt_eq_rpow];simp only[Real.rpow_two]
private lemma c9 {n : Type*} [FT n] :am (0:MX n n CC)=0:=by simp[am]
private lemma ey {n : Type*} [FT n] (A : MX n n CC) :0≤am A := Real.sqrt_nonneg _
private lemma cb {n : Type*} [FT n] (A : MX n n CC) : am Aᴴ=am A:=by
 simp only[am,cT,norm_star];rw[sC3]
private lemma da {n : Type*} [FT n] (A B : MX n n CC) : am (A+B)≤am A+am B:=by
 simp only[c8];exact @norm_add_le (MX n n CC) (@Matrix.frobeniusSeminormedAddCommGroup n n CC _ _
  _).toSeminormedAddGroup A B
private lemma db {n : Type*} [FT n] (A B : MX n n CC) : am (A*B)≤am A*am B:=by
 simp only[c8];exact Matrix.frobenius_norm_mul A B
private lemma cc {n : Type*} [FT n] (r : RR) (A : MX n n CC) : am (r•A) = |r| * am A:=by
 simp only[am,sA3,norm_smul,Real.norm_eq_abs,mul_pow,←fU]
 rw[Real.sqrt_mul (sq_nonneg |r|),sqrt_sq (abs_nonneg r)]
private lemma dc {n : Type*} [FT n] [DE n] {U : MX n n CC} (e : U ∈ UG n CC) (A : MX n n CC) :
 am (U*A)=am A:=by
 have c(B:MX n n CC):∑ i,∑ j,‖B i j‖ ^ 2=(Bᴴ*B).trace.re:=by
  rw[sC3];simp only[trace,dG2,mP3,cT,re_sum];exact(sC rfl fun j _=>sC rfl fun i _=>by
   rw[rD,jK,←ofReal_pow,ofReal_re]).symm
 have a:Uᴴ*U=1:=J1 e;simp only[am,c,jM,mA];rw[←mA Uᴴ,a,oM2]
private lemma ez {n : Type*} [FT n] [DE n] (A : MX n n CC) {U : MX n n CC} (c : U ∈ UG n CC) :
 am (A*U)=am A:=by
 have a:Uᴴ∈UG n CC:=J2 (by
  rw[sT,jJ];exact yU c)
 rw[←cb,jM,dc a,cb]
private lemma dd {n : Type*} [FT n] (A : MX n n CC) (i j : n) : ‖A i j‖≤am A:=by
 rw[am,←sqrt_sq (nG (A i j))]
 exact Real.sqrt_le_sqrt ((sL3 (f:=fun b=>‖A i b‖ ^ 2) (fun _ _=>sq_nonneg _) (mU j)).trans (sL3
  (f:=fun
  a=>∑ b,‖A a b‖ ^ 2) (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (mU i)))
private lemma de {n : Type*} [FT n] (A : MX n n CC) : am A≤(card n:RR) * ‖A‖:=by
 rw[am,←sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (nG A)),mul_pow];have a:∀ i j,‖A i j‖≤‖A‖:=fun i j
  =>
  (sL3 (f:=fun k=>‖A i k‖) (fun k _=>nG _) (mU j)).trans (by
    rw[Matrix.linfty_opNorm_def]
    have c:(∑ k,‖A i k‖)=((∑ k,‖A i k‖₊ : NNReal):RR):=by simp only[NNReal.coe_sum,coe_nnnorm]
    rw[c];exact NNReal.coe_le_coe.mpr (Finset.le_sup (f:=fun r=>∑ k,‖A r k‖₊) (mU i)))
 refine Real.sqrt_le_sqrt (le_trans (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _ =>
  pow_le_pow_left₀ (nG _) (a i j) 2) ?_)
 simp only[sK3,cU,nU];exact le_of_eq (by ring)
private lemma eD {n : Type*} [FT n] [DE n] {U V : MX n n CC} (c : U ∈ UG n CC) (e : V ∈ UG n CC)
 (m : ℕ) :am (U^m-V^m)≤(m:RR)*am (U-V):=by
 induction m with
 | zero=>simp[am]
 | succ m ih =>
  rw[show U^(m+1)-V^(m+1)=U*(U^m-V^m)+(U-V)*V^m by
   simp[pow_succ',bX,xB]]
  have a:V^m∈UG n CC:=Submonoid.pow_mem _ e m
  have:=da (U*(U^m-V^m)) ((U-V)*V^m)
  rw[dc c,ez _ a] at this;push_cast;linarith
private lemma a3 {n : Type*} [FT n] [DE n] {X : MX n n CC} (a : Xᴴ = -X) : exp X∈UG n CC:=by
 rw[uJ];rw[sT,←Matrix.exp_conjTranspose,a, ←Matrix.exp_add_of_commute (-X) X (Commute.neg_left
  (Commute.refl X)),neg_add_cancel,nX0]
private lemma aK {n : Type*} {X : MX n n CC} (a : Xᴴ = -X) (t : RR) : ((t:CC)•X)ᴴ = -((t:CC)•X):=by
 rw[jS,rD,jR,a,gS]
private lemma bI {n : Type*} [FT n] [DE n] (Z : MX n n CC) :
 HasDerivAt (fun s:RR=>exp ((s:CC)•Z)) Z 0:=by
 have l:SF (exp:MX n n CC→MX n n CC) (1:MX n n CC →L[RR] MX n n CC) 0:=hasStrictFDerivAt_exp_zero
 have o:HasDerivAt (fun s:RR=>s•Z) Z 0:=by
  have e:=(hasDerivAt_id (0:RR)).smul_const Z
  rwa [oS] at e
 have i:(0:RR)•Z=0:=zS2 RR Z;have c:HasFDerivAt (exp:MX n n CC→MX n n CC)
  (1:MX n n CC →L[RR] MX n n CC) ((0:RR)•Z):=i.symm▸l.hasFDerivAt
 have a:HasDerivAt (fun s:RR=>exp (s•Z)) Z 0:=by exact c.comp_hasDerivAt (0:RR) o
 have h:(fun s:RR=>exp (s•Z)) =(fun s:RR=>exp ((s:CC)•Z)):=funext fun s =>
  kA exp (xE fun _ _=>by simp)
 rwa [h] at a
private lemma eE {n : Type*} [FT n] [DE n] {X Y : MX n n CC} (r : Xᴴ = -X) (u : Yᴴ = -Y) : Tendsto
  (fun k:ℕ =>
   (exp ((((k:RR)⁻¹:RR):CC)•X) * exp ((((k:RR)⁻¹:RR):CC)•Y))^k)
  atTop (nhds (exp (X+Y))):=by
 let f:RR→MX n n CC:=fun s =>exp ((s:CC)•X)*exp ((s:CC)•Y) - exp ((s:CC)•(X+Y))
 have H:HasDerivAt f 0 0:=by
  have q:=(bI X).mul (bI Y);simp only[ofReal_zero,zS2,nX0,xO,oX] at q;have D:=q.sub (bI (X+Y))
  rwa [bS2] at D
 have J:f 0=0:=by simp[f]
 have A:Tendsto (fun s:RR=>s⁻¹•f s) (nhdsWithin 0 {(0:RR)}ᶜ) (nhds 0):=by
  have hs:=hasDerivAt_iff_tendsto_slope_zero.mp H
  have N:(fun t:RR=>t⁻¹•(f (0+t)-f 0))=(fun s:RR=>s⁻¹•f s) :=funext fun s=>by rw[zR,J,bZ]
  rwa [N] at hs
 refine tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mpr fun j => ?_
 rw[tendsto_atTop];intro c hε;let C:RR:=(card n:RR)+1;have e:0<C:=by positivity
 obtain⟨a,hδ,hδ_bound⟩:=Metric.tendsto_nhdsWithin_nhds.mp A (c/C) (div_pos hε e)
 obtain⟨K,hK⟩:=exists_nat_gt a⁻¹;refine⟨max K 1,fun k v => ?_⟩
 have o:0<k:=lL Nat.one_pos (le_trans (le_max_right K 1) v);have w:(0:RR)<(k:RR):=Nat.cast_pos.mpr o
 let s:RR:=(k:RR)⁻¹;have l:0<s:=inv_pos.mpr w;have z:dist s 0<a:=by
  rw[Real.dist_eq,bZ,abs_of_pos l];exact inv_lt_of_inv_lt₀ hδ
   (lL hK (Nat.cast_le.mpr (le_trans (le_max_left K 1) v)))
 have M : ‖s⁻¹•f s‖<c/C:=by
  simpa[dist_zero_right] using hδ_bound (Set.mem_compl_singleton_iff.mpr l.ne') z
 have y:(k:RR)*am (f s)<c:=by
  have V:am (s⁻¹•f s)=(k:RR)*am (f s):=by rw[cc,abs_of_pos (inv_pos.mpr l),inv_inv]
  have W:am (s⁻¹•f s)≤(card n:RR) * ‖s⁻¹•f s‖ :=de _
  have Z:(card n:RR) * ‖s⁻¹•f s‖≤C * ‖s⁻¹•f s‖ :=mul_le_mul_of_nonneg_right (by simp[C]) (nG _)
  calc
   (k:RR)*am (f s)≤C * ‖s⁻¹•f s‖:=V▸W.trans Z
   _<C*(c/C):=mul_lt_mul_of_pos_left M e
   _=c:=mul_div_cancel₀ c e.ne'
 let P:MX n n CC:=exp ((s:CC)•X)*exp ((s:CC)•Y);let Q:MX n n CC:=exp ((s:CC)•(X+Y))
 have E:P∈UG n CC:=mM _ (a3 (aK r s)) (a3 (aK u s));have G:Q∈UG n CC:=a3 (aK (by rw[jA,r,u,gD]) s)
 have F:Q^k=exp (X+Y):=by
  rw[←Matrix.exp_nsmul];have U:k•((s:CC)•(X+Y))=((k:CC)*(s:CC))•(X+Y):=by ext i j;simp;ring
  rw[U];have O:(k:CC)*((s:RR):CC)=1:=by
   simp only[s,Complex.ofReal_inv,Complex.ofReal_natCast];exact mI3 (Z2 o.ne')
  rw[O,oS]
 rw[dist_eq_norm,←F,←bA3];exact lt_of_le_of_lt ((dd (P^k-Q^k) i j).trans (eD E G k)) y
private structure bJ (n : Type*) [FT n] [DE n] (S : Set (MX n n CC)) :Prop where
 isClosed:IsClosed S
 subset_unitary:S⊆(UG n CC:Set (MX n n CC))
 one_mem:(1:MX n n CC)∈S
 mul_mem:∀{A B},A∈S→B∈S→A*B∈S
 inv_mem:∀{A},A∈S→Aᴴ∈S
private lemma bU {n : Type*} [FT n] [DE n] {S : Set (MX n n CC)} (c : bJ n S) : ∃ L:SM RR (MX n n
 CC), (L:Set (MX n n CC))=xC n S ∧ (∀ X∈L,Xᴴ = -X) ∧ (∀ X∈L,∀ Y∈L,X*Y-Y*X∈L) ∧
  (∀ g∈S,∀ X∈L,g*X*gᴴ∈L):=by
 let L:SM RR (MX n n CC) :=
  {
   carrier:=xC n S
   zero_mem':=⟨by simp,fun _=>by simpa using c.one_mem⟩
   smul_mem':=fun r X ⟨hX,hmem⟩ =>
    ⟨by simpa[real_smul] using aK hX r,fun t=>by
      have:(t:CC)•(r•X)=((t*r:RR):CC)•X:=by ext i j;simp;ring
      rw[this];exact hmem (t*r)⟩
   add_mem':=fun{X Y} ⟨hX,hXm⟩ ⟨hY,hYm⟩ =>
    ⟨by rw[jA,hX,hY,gD],fun t=>by
      have J:((t:CC)•X)ᴴ = -((t:CC)•X):=aK hX t;have K:((t:CC)•Y)ᴴ = -((t:CC)•Y):=aK hY t
      have D(k:ℕ):(exp ((((k:RR)⁻¹:RR):CC)•((t:CC)•X)) *exp ((((k:RR)⁻¹:RR):CC)•((t:CC)•Y)))^k∈S:=by
       have C:∀{A},A∈S→∀ m:ℕ,A^m∈S:=by
        intro A hA m
        induction m with
        | zero=>simpa using c.one_mem
        | succ m ih=>simpa[pow_succ] using c.mul_mem ih hA
       apply C
       have e(Z:MX n n CC):(((k:RR)⁻¹:RR):CC)•((t:CC)•Z)=((((k:RR)⁻¹*t:RR):CC))•Z:=by
        rw[sS2];push_cast;rfl
       rw[e X,e Y];exact c.mul_mem (hXm ((k:RR)⁻¹*t)) (hYm ((k:RR)⁻¹*t))
      rw[smul_add];exact c.isClosed.mem_of_tendsto (eE J K) (fV2 D)⟩}
 have o:∀ g∈S,∀ X∈L,g*X*gᴴ∈L:=by
  intro g l X ⟨hX,hXm⟩;have q:=c.subset_unitary l;let u:(MX n n CC)ˣ :=
   ⟨g,gᴴ,yU q,J1 q⟩
  refine⟨by simp[conjTranspose_mul,hX,mA],fun t => ?_⟩
  have:(t:CC)•(g*X*gᴴ)=u.1*((t:CC)•X)*u⁻¹.1:=by simp[u]
  rw[this,xU2 u ((t:CC)•X)];exact c.mul_mem (c.mul_mem l (hXm t)) (c.inv_mem l)
 have w:IsClosed (L:Set (MX n n CC)):=L.closed_of_finiteDimensional;have E:∀ X∈L,∀ Y∈L,X*Y-Y*X∈L:=by
  intro X hX Y hY;let a:RR→MX n n CC:=fun s =>exp ((s:CC)•X)*Y*(exp ((s:CC)•X))ᴴ
  have hγ_mem:∀ s:RR,a s∈L:=fun s=>o _ (hX.2 s) Y hY
  have hγ0:a 0=Y:=(by simp[a]);have F:HasDerivAt (fun s:RR=>exp ((s:CC)•X)) X 0 :=bI X
  have G:HasDerivAt (fun s:RR=>(exp ((s:CC)•X))ᴴ) (-X) 0:=by
   have e:(fun s:RR=>(exp ((s:CC)•X))ᴴ) =fun s:RR=>exp ((s:CC)•(-X)):=by
    ext s;rw[←Matrix.exp_conjTranspose,aK hX.1 s,gS]
   rw[e];exact bI (-X)
  have hdγ:HasDerivAt a (X*Y-Y*X) 0:=by
   have v:=(F.mul_const Y).mul G;simp only[ofReal_zero,zS2,nX0,jO,xO,oX,mul_neg,←bE2] at v;exact v
  have z:Tendsto (fun k:ℕ=>(((k+1:ℕ):RR))•(a (((k+1:ℕ):RR)⁻¹)-Y))
   atTop (nhds (X*Y-Y*X)):=by
   have H:=hasDerivAt_iff_tendsto_slope_zero.mp hdγ
   have y:Tendsto (fun k:ℕ=>(((k+1:ℕ):RR)⁻¹)) atTop (nhdsWithin 0 {(0:RR)}ᶜ):=by
    rw[tendsto_nhdsWithin_iff];refine⟨?_,fV2 fun k =>
     Set.mem_compl_singleton_iff.mpr (inv_ne_zero (Z2 (Nat.succ_ne_zero k)))⟩
    exact tendsto_inv_atTop_zero.comp
     (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
   have M:=H.comp y;refine M.congr fun k => ?_
   simp[comp_apply,zero_add,hγ0]
  exact w.mem_of_tendsto z (fV2 fun k=>L.smul_mem _ (L.sub_mem (hγ_mem _) hY))
 exact⟨L,rfl,fun X hX=>hX.1,E,o⟩
private lemma eG {n : Type*} [FT n] [DE n] {U1 U2q : MX n n CC} (r : U1 ∈ UG n CC)
 (u : U2q ∈ UG n CC) (E : am (U1 - 1) < 1 / 2)
 (F : am (U2q - 1) < 1 / 2)
 (l : U1 - U1ᴴ = U2q - U2qᴴ) :U1=U2q:=by
 set D:=U1-U2q;have q:Dᴴ=D:=by
  rw[show Dᴴ=U1ᴴ-U2qᴴ from jB _ _]
  ext i j;have:=cF (cF l i) j;simp[D] at this ⊢;linear_combination -this
 have y:(2:RR)•D = -((U1-1)ᴴ*D+D*(U2q-1)):=by
  have a:U1ᴴ*U1=1:=J1 r;have A:U2qᴴ*U2q=1:=J1 u;have z:U1ᴴ*U1-U2qᴴ*U2q=0:=by rw[a,A,bS2]
  have w:(U1-1)ᴴ*D+D*(U2q-1)+(2:CC)•D =U1ᴴ*U1-U2qᴴ*U2q:=by
   have c:D=U1ᴴ-U2qᴴ:=by rw[←q,jB]
   calc
    (U1-1)ᴴ*D+D*(U2q-1)+(2:CC)•D = (U1ᴴ-1)*(U1-U2q)+(U1ᴴ-U2qᴴ)*(U2q-1) +
     ((U1-U2q)+(U1ᴴ-U2qᴴ)):=by
     rw[jB,jO,two_smul]
     nth_rw 2 [c];nth_rw 3 [c]
    _=U1ᴴ*U1-U2qᴴ*U2q:=by simp only[xB,bX,mO,oM2];abel
  change((2:RR):CC)•D=_;push_cast;exact nR (w.trans z)
 have C:2*am D≤(am (U1-1)+am (U2q-1))*am D:=by
  have a:=kA am y;rw[cc,abs_of_pos (by norm_num:(0:RR)<2),show -((U1-1)ᴴ*D+D*(U2q-1)) =
    (-1:RR)•((U1-1)ᴴ*D+D*(U2q-1)) by rw[oN2],
   cc,abs_neg,abs_one,oX] at a
  have v:=cb (U1-1);have e:=db (U1-1)ᴴ D;rw[v] at e
  linarith[da ((U1-1)ᴴ*D) (D*(U2q-1)),e,db D (U2q-1)]
 have o:am D=0:=by by_contra h;have hp:0<am D:=lt_of_le_of_ne (ey D) (nY h);nlinarith
 exact yZ3 (xE fun i j=>norm_eq_zero.mp (lT ((dd D i j).trans o.le) (nG _)))
private lemma eH {n : Type*} [FT n] [DE n] (L M : SM RR (MX n n CC)) : SF (fun q:L×M=>exp q.1.1*exp
 q.2.1)
  ((L.subtypeL.comp (ContinuousLinearMap.fst RR L M)) +
   (M.subtypeL.comp (ContinuousLinearMap.snd RR L M))) 0:=by
 let a:L×M →L[RR] MX n n CC:=L.subtypeL.comp (ContinuousLinearMap.fst RR L M)
 let c:L×M →L[RR] MX n n CC:=M.subtypeL.comp (ContinuousLinearMap.snd RR L M)
 have e:SF (exp:MX n n CC→MX n n CC) (1:MX n n CC →L[RR] MX n n CC) (a 0):=by
  rw[map_zero];exact hasStrictFDerivAt_exp_zero
 have h:SF (exp:MX n n CC→MX n n CC) (1:MX n n CC →L[RR] MX n n CC) (c 0):=by
  rw[map_zero];exact hasStrictFDerivAt_exp_zero
 have l:=HasStrictFDerivAt.mul' (e.comp (0:L×M) a.hasStrictFDerivAt)
  (h.comp (0:L×M) c.hasStrictFDerivAt)
 have i:(exp (a 0)•((1:MX n n CC →L[RR] MX n n CC).comp c) +((1:MX n n CC →L[RR] MX n n CC).comp
  a).smulRight (exp (c 0))) =
  a+c:=ContinuousLinearMap.ext fun q=>by
  change exp (a 0)*c q+a q*exp (c 0)=a q+c q;rw[map_zero,map_zero,nX0,oM2,mO,add_comm]
 exact i▸l
private lemma eK {n : Type*} [FT n] [DE n] {S : Set (MX n n CC)} (z : bJ n S) :
 ∃ a:RR,0<a∧∀ g∈S,‖g-1‖<a→∃ X∈xC n S,exp X=g:=by
 obtain⟨L,b1,H,_,_⟩:=bU z;let U_alg:SM RR (MX n n CC) :=
  {
   carrier:=ca n
   zero_mem':=by simp[ca]
   add_mem':=fun{A B} hA hB=>by change(A+B)ᴴ = -(A+B);rw[jA,hA,hB,gD]
   smul_mem':=fun r A hA=>by change(r•A)ᴴ = -(r•A);simpa[real_smul] using aK hA r}
 obtain⟨M0,cA⟩:=Submodule.exists_isCompl (L.comap U_alg.subtype)
 let M:SM RR (MX n n CC):=M0.map U_alg.subtype;have a1:∀ X∈L,X∈M→X=0:=fun X hXL ⟨y,hyM,hyX⟩=>by
  have er:y∈L.comap U_alg.subtype:=by change(U_alg.subtype y)∈L;rwa [hyX]
  have ep:y=0:=(sB RR).mp (cA.inf_eq_bot▸show y∈L.comap U_alg.subtype⊓M0 from ⟨er,hyM⟩)
  rw[←hyX,ep];rfl
 have ac(Z:U_alg):∃(X:L) (Y:M),X.1+Y.1=Z.1:=by
  obtain⟨x,hx,y,hy,ek⟩:=mem_sup.mp (cA.sup_eq_top.symm▸Submodule.mem_top (x:=Z))
  exact⟨⟨x.1,hx⟩,⟨y.1,y,hy,rfl⟩,kA Subtype.val ek⟩
 let c2:(L×M) →ₗ[RR] U_alg :=
  (L.subtype.coprod M.subtype).codRestrict U_alg
   (fun q=>U_alg.add_mem (H q.1.1 q.1.2) (by obtain⟨y,_,e⟩:=q.2.2;change q.2.1∈U_alg;exact e▸y.2))
 let c1:(L×M) ≃ₗ[RR] U_alg:=LinearEquiv.ofBijective c2
  ⟨fun l o d4=>by
   have O:(l.1.1-o.1.1)+(l.2.1-o.2.1)=0:=by
    have hv:l.1.1+l.2.1=o.1.1+o.2.1:=kA Subtype.val d4
    calc
     (l.1.1-o.1.1)+(l.2.1-o.2.1) = (l.1.1+l.2.1)-(o.1.1+o.2.1):=by abel
     _=0:=wZ3 hv
   have cB:l.1.1-o.1.1 = -(l.2.1-o.2.1):=nL O
   have D:l.1.1-o.1.1=0 :=a1 _ (L.sub_mem l.1.2 o.1.2) (cB▸M.neg_mem (M.sub_mem l.2.2 o.2.2))
   have E:l.2.1-o.2.1=0:=neg_eq_zero.mp (cB.symm.trans D);exact pE2 (sX (yZ3 D)) (sX (yZ3 E)),
   fun Z=>let⟨X,Y,hXY⟩:=ac Z;⟨(X,Y),sX hXY⟩⟩
 let e:(L×M) ≃L[RR] U_alg:=c1.toContinuousLinearEquiv;let w:MX n n CC →L[RR] U_alg :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A=>⟨(1/2:RR)•(A-Aᴴ),by
    change((1/2:RR)•(A-Aᴴ))ᴴ = -((1/2:RR)•(A-Aᴴ));rw[jS,sV,jB,jJ,←gS,neg_sub]⟩
    map_add':=fun A B=>sX (by
     change(1/2:RR)•(A+B-(A+B)ᴴ) =(1/2:RR)•(A-Aᴴ)+(1/2:RR)•(B-Bᴴ);rw[jA,←smul_add];congr 1;abel)
    map_smul':=fun r A=>sX (by
     change(1/2:RR)•(r•A-(r•A)ᴴ) =r•((1/2:RR)•(A-Aᴴ));rw[jS,sV,←smul_sub,smul_comm])}
 let Ψ:L×M→MX n n CC:=fun p=>exp p.1.1*exp p.2.1
 let Φ:L×M→U_alg:=fun p=>w (Ψ p)
 have hdΨ:SF Ψ _ 0:=eH L M;have hdΦ:SF Φ (e:L×M →L[RR] U_alg) 0:=by
  have hc:=w.hasStrictFDerivAt.comp (0:L×M) hdΨ
  have bt:(e:L×M →L[RR] U_alg)=w.comp ((L.subtypeL.comp (ContinuousLinearMap.fst RR L M)) +
    (M.subtypeL.comp (ContinuousLinearMap.snd RR L M))):=by
   refine ContinuousLinearMap.ext fun⟨X,Y⟩=>sX ?_
   change X.1+Y.1=(1/2:RR)•((X.1+Y.1)-(X.1+Y.1)ᴴ)
   have c4:Y.1ᴴ = -Y.1:=(by obtain⟨y,_,e⟩:=Y.2;exact e▸y.2)
   rw[jA,H X.1 X.2,c4,show X.1+Y.1-(-X.1 + -Y.1)=(2:RR)•(X.1+Y.1) by rw[two_smul];abel,sS2]
   norm_num
  exact bt▸hc
 let i:=hdΦ.toOpenPartialHomeomorph Φ
 have ba:(0:L×M)∈i.source:=hdΦ.mem_toOpenPartialHomeomorph_source;have hΦ0:Φ 0=0:=by simp[Φ,Ψ,w]
 have hcontΨ:CN Ψ :=(xK.comp (cV.comp continuous_fst)).mul (xK.comp (cV.comp continuous_snd))
 have a2:CN (fun A:MX n n CC=>am A):=by unfold am;fun_prop
 have hΨ_near:∀ᶠ p:L×M in nhds 0,am (Ψ p-1)<(1/2:RR):=by
  have:Tendsto (fun p:L×M=>am (Ψ p-1)) (nhds 0) (nhds 0):=by
   have O:am (Ψ 0-1)=0:=(by simp[Ψ,c9]);exact O▸(a2.comp (hcontΨ.sub cK)).tendsto 0
  exact this.eventually (gt_mem_nhds (by norm_num))
 obtain⟨F,dm,c0⟩:∃ F:RR,0<F∧∀ Y:M,‖Y‖<F→exp Y.1∈S→Y=0:=by
  by_contra c5;have cf:∀ k:ℕ,∃ Y:M,‖Y‖<1/((k:RR)+1)∧exp Y.1∈S∧Y≠0 :=fun k=>by
    by_contra P;exact c5 ⟨1/((k:RR)+1),by positivity,fun Y D E =>
     bK fun h3=>P ⟨Y,D,E,h3⟩⟩
  choose Y hYn hYS hY0 using cf;let u:ℕ→M:=fun k=>‖Y k‖⁻¹•Y k
  have ea k:u k∈sphere (0:M) 1:=by
   simp[u,norm_smul,iV (norm_ne_zero_iff.mpr (show (Y k).1≠0 from fun e=>hY0 k (sX e)))]
  obtain⟨v,eg,i,hφm,hφt⟩:=(isCompact_sphere (0:M) 1).isSeqCompact ea;have ef:v.1∈L:=by
   rw[←sK2,b1];refine⟨(show v.1∈U_alg from let⟨y,_,e⟩:=v.2;e▸y.2),fun t =>
    have e2:Tendsto (fun k=>((⌊t / ‖Y (i k)‖⌋ : RR)•(Y (i k)).1)) atTop (nhds (t•v.1)) := ?_
    z.isClosed.mem_of_tendsto ((xK.tendsto (t•v.1)).comp e2) (fV2 fun k => ?_)⟩
   · have d3:Tendsto (fun k=>‖Y (i k)‖) atTop (nhds 0) :=squeeze_zero (fun _=>nG _) (fun k=>(hYn (i
      k)).le)
       ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=RR)).comp hφm.tendsto_atTop)
     have e1:Tendsto (fun k=>(⌊t / ‖Y (i k)‖⌋ : RR) * ‖Y (i k)‖) atTop (nhds t):=by
      refine tendsto_atTop.mpr fun c hε => ?_
      obtain⟨N,hN⟩:=tendsto_atTop.mp d3 c hε;refine⟨N,fun k P => ?_⟩
      have G:0<‖Y (i k)‖:=norm_pos_iff.mpr (hY0 (i k))
      have D:=mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖Y (i k)‖)) G.le
      have E:=mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / ‖Y (i k)‖)) G
      rw[div_mul_cancel₀ t G.ne'] at D E;rw[dX,oX] at E
      have h3 : ‖Y (i k)‖<c:=by simpa[Real.dist_eq,abs_of_pos G] using hN k P
      rw[Real.dist_eq,abs_lt];constructor<;>linarith
     have e0:(fun k=>((⌊t / ‖Y (i k)‖⌋ : RR)•(Y (i k)).1)) =
      fun k=>((⌊t / ‖Y (i k)‖⌋ : RR) * ‖Y (i k)‖)•(u (i k)).1:=funext fun k=>by
      have hn : ‖(Y (i k)).1‖≠0:=norm_ne_zero_iff.mpr (kN3 (hY0 (i k)));simp[u,sS2,aX,mI3 hn]
     rw[e0];exact e1.smul (cV.continuousAt.tendsto.comp hφt)
   · have W(m:ℕ):exp ((m:ℕ)•(Y (i k)).1)∈S:=by
      induction m with
      | zero=>simpa using z.one_mem
      | succ m ih =>
       rw[add_nsmul,one_nsmul,Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left m)]
       exact z.mul_mem ih (hYS (i k))
     dsimp only[comp_apply];rw[Int.cast_smul_eq_zsmul RR]
     rcases Int.eq_nat_or_neg ⌊t / ‖Y (i k)‖⌋ with ⟨m,U|U⟩
     · rw[U,natCast_zsmul];exact W m
     · rw[U,neg_zsmul,natCast_zsmul]
       have dw:((m:ℕ)•(Y (i k)).1)ᴴ = -((m:ℕ)•(Y (i k)).1) :=U_alg.nsmul_mem (let⟨y,_,e⟩:=(Y (i
        k)).2;e▸y.2) m
       have ev:=z.subset_unitary (W m);have c6:=z.inv_mem (W m)
       have d2:exp (-(m•(Y (i k)).1)) =(exp (m•(Y (i k)).1))ᴴ :=(kA exp dw.symm).trans
        (Matrix.exp_conjTranspose _)
       exact d2.symm▸c6
  have eb:v.1=0:=a1 v.1 ef v.2;have : ‖v‖=1:=(by simpa using eg);simp[show v=0 from sX eb] at this
 let V:Set (L×M) :=
  i.source∩({p:L×M | am (Ψ p-1)<(1/2:RR)}∩ball (0:L×M) F)
 have aA:IsOpen V :=i.open_source.inter ((isOpen_lt (a2.comp (hcontΨ.sub cK)) cK).inter
  Metric.isOpen_ball)
 have d1:(0:L×M)∈V :=⟨ba,by simp[Ψ,c9],Metric.mem_ball_self dm⟩
 have ab:IsOpen (i '' V):=i.isOpen_image_of_subset_source aA Set.inter_subset_left
 have c3:(0:U_alg)∈i '' V:=⟨0,d1,hΦ0⟩;have ad:CN (fun g:MX n n CC=>w g):=w.continuous
 have c7 : {g:MX n n CC | w g∈i '' V}∈nhds (1:MX n n CC):=by
  refine(ab.preimage ad).mem_nhds ?_
  have cj:w 1=0:=sX (by simp[w]);change w 1∈i '' V;rwa [cj]
 obtain⟨δ₀,hδ₀,hδ₀_sub⟩:=Metric.mem_nhds_iff.mp c7;let C:RR:=(card n:RR)+1;have J:0<C:=by positivity
 refine⟨min δ₀ ((1/2)/C),lt_min hδ₀ (div_pos (by norm_num) J),fun g hg d0 => ?_⟩
 have b0:w g∈i '' V :=hδ₀_sub (by simpa[Metric.mem_ball,dist_eq_norm] using lL d0 (min_le_left _ _))
 obtain⟨⟨X,Y⟩,⟨_,hΨ_lt,hball⟩,hφ_eq⟩:=b0;have an:Ψ (X,Y)-(Ψ (X,Y))ᴴ=g-gᴴ:=by
  have cm:(1/2:RR)•(Ψ (X,Y)-(Ψ (X,Y))ᴴ) =(1/2:RR)•(g-gᴴ):=kA Subtype.val hφ_eq
  have:=kA ((2:RR) • ·) cm
  simpa[sS2] using this
 have hΨ_unit:Ψ (X,Y)∈UG n CC :=mM _ (a3 (H X.1 X.2)) (a3 (by obtain⟨y,_,e⟩:=Y.2;exact e▸y.2))
 have bb:am (g-1)<1/2:=by
  calc
   am (g-1)≤(card n:RR) * ‖g-1‖:=de _
   _≤C * ‖g-1‖:=mul_le_mul_of_nonneg_right (by simp[C]) (nG _)
   _<C*((1/2)/C):=mul_lt_mul_of_pos_left (lL d0 (min_le_right _ _)) J
   _=1/2:=mul_div_cancel₀ _ J.ne'
 have b2:Ψ (X,Y)=g :=eG hΨ_unit (z.subset_unitary hg) hΨ_lt bb an
 have K:X.1∈xC n S:=b1▸X.2;have aa:(exp X.1)ᴴ*exp X.1=1 :=J1 (a3 K.1)
 have aB:exp Y.1∈S:=by
  have D:(exp X.1)ᴴ*g∈S :=z.mul_mem (z.inv_mem (by simpa using K.2 1)) hg
  simpa[←b2,Ψ,←mA,aa] using D
 have be : ‖Y‖<F :=lt_of_le_of_lt (le_max_right ‖X‖ ‖Y‖) (by
  simpa[Metric.mem_ball,dist_zero_right] using hball)
 have hY0:Y=0:=c0 Y be aB;refine⟨X.1,K,?_⟩
 simpa[Ψ,hY0] using b2
/-- Lie algebra of a closed unitary subgroup. -/
theorem cartan_vonNeumann_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (GeneralLinearGroup n ℂ)}
    (hG_cpt : IsCompact (G : Set (GeneralLinearGroup n ℂ)))
    (hG_unit : ∀ g ∈ G, g.1 ∈ unitaryGroup n ℂ) :
    ∃ G₀ : Subgroup (GeneralLinearGroup n ℂ),
      G₀ ≤ G ∧
      (∀ g ∈ G, ∀ h ∈ G₀, g * h * g⁻¹ ∈ G₀) ∧
      (G₀ : Set (GeneralLinearGroup n ℂ)) = glIdentityComponent G ∧
      IsCompact (G₀ : Set (GeneralLinearGroup n ℂ)) ∧
      IsPathConnected (G₀ : Set (GeneralLinearGroup n ℂ)) ∧
      (∀ X : Matrix n n ℂ,
        X ∈ matrixLieAlg n (glMatrixSet G₀) ↔ X ∈ matrixLieAlg n (glMatrixSet G)) ∧
      G₀ = Subgroup.closure
        {g : GeneralLinearGroup n ℂ |
          ∃ X ∈ matrixLieAlg n (glMatrixSet G), g.1 = NormedSpace.exp X} ∧
      Set.Finite (Set.range fun g : G =>
        (fun h : GeneralLinearGroup n ℂ => (g : GeneralLinearGroup n ℂ) * h) ''
          (G₀ : Set (GeneralLinearGroup n ℂ))) := by
 have hS:bJ n (gM G) :={
   isClosed:=(hG_cpt.image uC2).isClosed
   subset_unitary:=fun _ ⟨g,hg,hge⟩=>hge▸hG_unit g hg
   one_mem:=⟨1,G.one_mem,rfl⟩
   mul_mem:=fun⟨g1,cA,e1⟩ ⟨g2,h2q,e2⟩ =>
    ⟨g1*g2,G.mul_mem cA h2q,by dsimp only at e1 e2 ⊢;rw[uW,e1,e2]⟩
   inv_mem:=fun⟨g,hg,e⟩ =>
    ⟨g⁻¹,G.inv_mem hg,by
     subst e;exact uI2 (show g.1ᴴ*g.1=1 from J1 (hG_unit g hg))⟩}
 let w:Set (MG n CC) :=
  {g | ∃ X∈xC n (gM G),g.1=exp X}
 let G₀:SG (MG n CC):=Subgroup.closure w;have bb:w⊆(G:Set (MG n CC)):=by
  intro g ⟨X,hX,hge⟩;obtain⟨g',d3,cj⟩:=hX.2 1;have d2:g=g':=uX (by simpa[hge] using cj.symm)
  exact d2▸d3
 have r:G₀<=G:=(cL3 G).mpr bb;let D:∀{X:MX n n CC},Xᴴ = -X ->
  MG n CC:=fun{X} hX =>
  let hu:=a3 hX
  ⟨exp X,(exp X)ᴴ,yU hu,J1 hu⟩
 obtain⟨L,bt,_,_,ba⟩:=bU hS;have ad:∀ g∈G,∀ h∈G₀,g*h*g⁻¹∈G₀:=by
  intro g hg h l;refine Subgroup.closure_induction (k:=w) (p:=fun h _=>g*h*g⁻¹∈G₀) (fun a o=>by
    obtain⟨X,hX,M⟩:=o;have cB:X∈L:=by rw[<-sK2,bt];exact hX
    have c6:g.1*X*g.1ᴴ∈xC n (gM G):=by rw[<-bt];exact ba g.1 ⟨g,hg,rfl⟩ X cB
    refine sC4 ⟨g.1*X*g.1ᴴ,c6,?_⟩
    have c0:g⁻¹.1=g.1ᴴ :=uI2 (J1 (hG_unit g hg));rw[uW,uW,M,<-c0,<-xU2 g X])
   (by simp[G₀.one_mem])
   (fun a b _ _ o hb=>by
    have:g*(a*b)*g⁻¹=(g*a*g⁻¹)*(g*b*g⁻¹):=by group
    rw[this];exact G₀.mul_mem o hb)
   (fun a _ o=>by
    have:g*a⁻¹*g⁻¹=(g*a*g⁻¹)⁻¹:=by group
    rw[this];exact G₀.inv_mem o) l
 have Z:PC (G₀:Set (MG n CC)):=by
  refine⟨1,G₀.one_mem,fun{h} l => ?_⟩
  have aB:∀ a∈w,JI (G₀:Set _) 1 a:=fun a ⟨X,hX,M⟩=>by
   let γfun:RR->MG n CC:=fun t =>D (aK hX.1 t)
   have hγ_cont:CN γfun:=Units.continuous_iff.mpr ⟨xK.comp (rC.smul cK),(xK.comp (rC.smul
    cK)).matrix_conjTranspose⟩
   let c:Path (1:MG n CC) a :=
    {
     toContinuousMap:=⟨fun t=>γfun t.1,hγ_cont.comp cV⟩
     source':=uX (by simp[γfun,D])
     target':=uX (by simp[γfun,D,M])}
   exact⟨c,fun t=>sC4 ⟨(t.1:CC)•X,⟨aK hX.1 t.1,fun s=>by
     rw[sS2,<-ofReal_mul];exact hX.2 (s*t.1)⟩,rfl⟩⟩
  exact Subgroup.closure_induction (k:=w) (p:=fun h _=>JI (G₀:Set _) 1 h) aB (JoinedIn.refl
   G₀.one_mem)
   (fun a b K _ Y jb=>by
    obtain⟨c,hγ⟩:=jb;let γs:Path a (a*b) :=
     {
      toContinuousMap:=⟨fun t=>a*c t,cK.mul c.continuous⟩
      source':=by simp
      target':=by simp}
    exact Y.trans ⟨γs,fun t=>G₀.mul_mem K (hγ t)⟩)
   (fun a K Y=>by
    obtain⟨c,hγ⟩:=Y;let γi:Path 1 a⁻¹ :=
     {toContinuousMap := ⟨fun t=>a⁻¹*c (unitInterval.symm t), cK.mul (c.continuous.comp
      unitInterval.continuous_symm)⟩
      source':=by simp
      target':=by simp}
    exact⟨γi,fun t=>G₀.mul_mem (G₀.inv_mem K) (hγ _)⟩) l
 obtain⟨i,hδ,d4⟩:=eK hS;let Vc (a:MG n CC):Set (MG n CC) :=
  ⋃ h:G₀,{g | ‖((a*h.1)⁻¹*g).1-1‖ < i}
 have y a:IsOpen (Vc a):=isOpen_iUnion fun h =>isOpen_lt ((uC2.comp (cK.mul cI)).sub cK).norm cK
 have v:∀ a∈G,Vc a∩(G:Set _)=(a * ·) '' (G₀:Set _):=fun a o=>Set.ext fun g =>
  ⟨fun⟨z,u⟩=>by
   obtain⟨⟨h,l⟩,hlt⟩:=iU3.mp z
   obtain⟨X,hX,d0⟩ :=d4 _ ⟨_,G.mul_mem (G.inv_mem (G.mul_mem o (r l))) u,rfl⟩ hlt
   exact⟨h*((a*h)⁻¹*g),G₀.mul_mem l (sC4 ⟨X,hX,d0.symm⟩),by group⟩,
   by rintro⟨h,l,rfl⟩;exact⟨iU3.mpr ⟨⟨h,l⟩,by
    change ‖((a*h)⁻¹*(a*h)).1-1‖ < i;simp[hδ]⟩,G.mul_mem o (r l)⟩⟩
 have ab:∀ a∈G,∃ V,IsOpen V/\V∩(G:Set _)=(a * ·) '' (G₀:Set _) :=fun a o=>⟨Vc a,y a,v a o⟩
 have an:=y 1;have A:Vc 1∩(G:Set _)=(G₀:Set _):=by simpa using v 1 G.one_mem
 let V1q:=Vc 1;let W1:Set (MG n CC):=⋃ (a:G) (_:a.1∉G₀),Vc a.1
 have a1:IsOpen W1:=isOpen_iUnion fun a=>isOpen_iUnion fun _=>y a.1
 have H:W1∩(G:Set _)=(G:Set _)\(G₀:Set _):=Set.ext fun g =>
  ⟨fun⟨z,u⟩=>by
   obtain⟨a,o,P⟩:=by simpa only[W1,iU3] using z
   obtain⟨h,l,rfl⟩:g∈(a.1 * ·) '' (G₀:Set _):=v a.1 a.2▸⟨P,u⟩
   exact⟨u,fun q=>o (by simpa using G₀.mul_mem q (G₀.inv_mem l))⟩,
   fun⟨u,E⟩=>⟨Set.mem_iUnion₂.mpr ⟨⟨g,u⟩,E,iU3.mpr ⟨⟨1,G₀.one_mem⟩,by
    change ‖((g*1)⁻¹*g).1-1‖ < i;simp[hδ]⟩⟩,u⟩⟩
 have aa:IsClosed (G₀:Set (MG n CC)) :=(show (G₀:Set _)=(G:Set _)∩W1ᶜ from Set.ext fun g=>by
   have hw:=Set.ext_iff.mp H g;by_cases hg:g∈(G:Set _)
   · exact⟨fun h=>⟨hg,fun m=>(hw.mp ⟨m,hg⟩).2 h⟩,fun⟨_,nm⟩=>bK fun h=>nm (hw.mpr ⟨hg,h⟩).1⟩
   · exact⟨fun h=>(hg (r h)).elim,fun h=>(hg h.1).elim⟩) ▸
   hG_cpt.isClosed.inter a1.isClosed_compl
 have aA:IK (G₀:Set (MG n CC)) :=hG_cpt.of_isClosed_subset aa r
 have ac:(G₀:Set (MG n CC))=xG G:=by
  apply subset_antisymm
  · exact Z.isConnected.isPreconnected.subset_connectedComponentIn G₀.one_mem r
  · have b1:IC (xG G) :=isConnected_connectedComponentIn_iff.mpr G.one_mem
    have C:xG G⊆(G:Set _):=connectedComponentIn_subset _ _
    have c1:(1:MG n CC)∈xG G :=mem_connectedComponentIn G.one_mem
    have a2:xG G⊆V1q∪W1:=by
     intro g hg;by_cases E:g∈(G₀:Set _)
     · left;exact(A▸E).1
     · right
       have:g∈(G:Set _)\(G₀:Set _):=⟨C hg,E⟩
       exact(H.symm▸this).1
    have c5 : ¬(xG G∩(V1q∩W1)).Nonempty:=by
     rintro⟨g,hg,N,O⟩;have h1:g∈(G₀:Set _):=A▸⟨N,C hg⟩;have h2:g∈(G:Set _)\(G₀:Set _):=H▸⟨O,C hg⟩
     exact h2.2 h1
    have c3:(xG G∩V1q).Nonempty:=by
     have cm:(1:MG n CC)∈(G₀:Set _):=G₀.one_mem;rw[<-A] at cm;exact⟨1,c1,cm.1⟩
    have b0 : ¬(xG G∩W1).Nonempty:=fun c4 =>
     c5 (b1.isPreconnected V1q W1 an a1 a2 c3 c4)
    intro g hg;have N:g∈V1q:=rR3 (a2 hg) fun O=>b0 ⟨g,hg,O⟩
    exact A▸⟨N,C hg⟩
 have be(X:MX n n CC):X∈xC n (gM G₀)↔X∈xC n (gM G):=by
  refine⟨fun⟨hX,z⟩=>⟨hX,fun t=>let⟨g,hg,e⟩:=z t;⟨g,r hg,e⟩⟩,fun hX=>⟨hX.1,fun t => ?_⟩⟩
  refine⟨D (aK hX.1 t),sC4 ?_,rfl⟩
  exact⟨(t:CC)•X,⟨aK hX.1 t,fun s=>by
    rw[sS2,<-ofReal_mul];exact hX.2 (s*t)⟩,rfl⟩
 let J:G->Set (MG n CC):=fun g =>(fun h=>(g:MG n CC)*h) '' (G₀:Set _)
 have cf:Set.Finite (Set.range J):=by
  choose V y v using fun a:G=>ab a.1 a.2
  have c7:(G:Set _)⊆⋃ a:G,V a:=by
   intro g hg;refine iU3.mpr ⟨⟨g,hg⟩,?_⟩
   have:g∈V ⟨g,hg⟩∩(G:Set _):=by rw[v ⟨g,hg⟩];exact⟨1,G₀.one_mem,xO g⟩
   exact this.1
  obtain⟨F,c2⟩:=hG_cpt.elim_finite_subcover V y c7;refine(F.finite_toSet.image J).subset ?_
  rintro _ ⟨g,rfl⟩;have b2:=c2 g.2;simp only[iU3] at b2;obtain⟨a,d1,P⟩:=b2
  have:g.1∈V a∩(G:Set _):=⟨P,g.2⟩
  rw[v a] at this;obtain⟨h,l,U⟩:=this;refine⟨a,d1,?_⟩
  ext x;simp only[J,Set.mem_image,sK2];constructor
  · rintro⟨k,W,rfl⟩;exact⟨h⁻¹*k,G₀.mul_mem (G₀.inv_mem l) W,by dsimp only at U;rw[<-U];group⟩
  · rintro⟨k,W,rfl⟩;exact⟨h*k,G₀.mul_mem l W,by rw[<-U,aX]⟩
 exact⟨G₀,r,ad,ac,aA,Z,be,rfl,cf⟩
private theorem df {n : Type*} [FT n] [DE n] {G1 G2 : SG (MG n CC)} (D : IK (G1 : Set (MG n CC)))
 (A : ∀ g ∈ G1, g.1 ∈ UG n CC)
 (E : IK (G2 : Set (MG n CC)))
 (C : ∀ g ∈ G2, g.1 ∈ UG n CC) :
 (xG G1⊆xG G2 ↔ xC n (gM G1)⊆xC n (gM G2)) ∧
 (xG G1=xG G2 ↔ xC n (gM G1)=xC n (gM G2)):=by
 obtain⟨H1,_,_,i,_,_,q,u,_⟩:=cartan_vonNeumann_unitary D A
 obtain⟨H2,_,_,l,_,_,r,v,_⟩:=cartan_vonNeumann_unitary E C
 have o:xG G1⊆xG G2 ↔
  xC n (gM G1)⊆xC n (gM G2):=by
  rw[←i,←l];constructor
  · intro c X a;rw[←r];have w:X∈xC n (gM H1):=(q X).mpr a
    exact⟨w.1,fun t=>let⟨g,hg,e⟩:=w.2 t;⟨g,c hg,e⟩⟩
  · intro c;change H1≤H2;rw[u,v];exact closure_mono fun g ⟨X,a,e⟩=>⟨X,c a,e⟩
 exact⟨o,⟨fun h=>Set.Subset.antisymm (o.mp h.subset) (by
   have z:xG G2⊆xG G1 →
    xC n (gM G2)⊆xC n (gM G1):=by
    intro c X a;rw[←q];have y:X∈xC n (gM H2):=(r X).mpr a
    exact⟨y.1,fun t=>let⟨g,hg,e⟩:=y.2 t; ⟨g,i.symm▸c (l▸hg),e⟩⟩
   exact z h.superset),
   fun h=>Set.Subset.antisymm (o.mpr h.subset) (by
    rw[←i,←l];change H2≤H1;rw[u,v];exact closure_mono fun g ⟨X,a,e⟩=>⟨X,h.superset a,e⟩)⟩⟩
/-- Normalized partial trace on factor `j`. -/
noncomputable def factorTraceProj {p : ℕ} {d : Fin p → ℕ} (j : Fin p)
    (X : Matrix (TensorIdx d) (TensorIdx d) ℂ) : Matrix (TensorIdx d) (TensorIdx d) ℂ :=
  fun x y =>
    if x j = y j then
      ((d j : ℂ)⁻¹) * ∑ a : Fin (d j), X (Function.update x j a) (Function.update y j a)
    else 0
open Mathoverflow158540 renaming factorTraceProj -> xH
private def ag {p} {d : Fin p → ℕ} (j : Fin p)
 (A : MX (Fin (d j)) (Fin (d j)) CC) :MX (zA d) (zA d) CC :=
 zD fun i=>if h:i=j then h▸A else 1
private def aF {p : ℕ} (d : Fin p → ℕ) (j : Fin p) : Set (MX (zA d) (zA d) CC) := {Y |
 ∃ A:MX (Fin (d j)) (Fin (d j)) CC, Aᴴ = -A∧A.trace=0∧Y=ag j A}
def isotypicSet {p : ℕ} (d : Fin p → ℕ) (S : Finset (Fin p)) :
 Set (Matrix (TensorIdx d) (TensorIdx d) ℂ) :=
 {X | Xᴴ = -X ∧ (∀ j∈S,factorTraceProj j X=0)∧(∀ j∉S,factorTraceProj j X=X)}
open Mathoverflow158540 renaming isotypicSet -> xL
private abbrev iT:=@xL
lemma isotypicSet_zero_mem {p : ℕ} (d : Fin p → ℕ) (S : Finset (Fin p)) :(0:Matrix (TensorIdx d)
 (TensorIdx d) ℂ)∈isotypicSet d S :=
 ⟨by simp,fun _ _=>by ext;simp[factorTraceProj],fun _ _=>by ext;simp[factorTraceProj]⟩
lemma isotypicSet_add_mem {p : ℕ} {d : Fin p → ℕ} {S : Finset (Fin p)}
 {X Y : Matrix (TensorIdx d) (TensorIdx d) ℂ}
 (hX : X ∈ isotypicSet d S) (hY : Y ∈ isotypicSet d S) :X+Y∈isotypicSet d S:=by
 have h j:factorTraceProj j (X+Y)=factorTraceProj j X+factorTraceProj j Y:=by
  ext x y;by_cases c:x j=y j <;> simp[factorTraceProj,c,sD,mul_add]
 exact⟨by rw[jA,hX.1,hY.1,gD],fun j a=>by rw[h,hX.2.1 j a,hY.2.1 j a,dZ],
  fun j a=>by rw[h,hX.2.2 j a,hY.2.2 j a]⟩
lemma isotypicSet_smul_mem {p : ℕ} {d : Fin p → ℕ} {S : Finset (Fin p)} (r : ℝ)
 {X : Matrix (TensorIdx d) (TensorIdx d) ℂ} (hX : X ∈ isotypicSet d S) :
 r•X∈isotypicSet d S:=by
 have h j:factorTraceProj j (r•X)=r•factorTraceProj j X:=by
  ext x y;by_cases c:x j=y j <;> simp[factorTraceProj,c,real_smul,<-fU,mul_left_comm]
 exact⟨by rw[jS,sV,hX.1,gS],fun j a=>by rw[h,hX.2.1 j a,sZ4],fun j a=>by rw[h,hX.2.2 j a]⟩
noncomputable def isotypicSubmodule {p : ℕ} (d : Fin p → ℕ) (S : Finset (Fin p)) :Submodule ℝ
 (Matrix (TensorIdx d) (TensorIdx d) ℂ) where
 carrier:=isotypicSet d S
 zero_mem':=isotypicSet_zero_mem d S
 add_mem':=isotypicSet_add_mem
 smul_mem':=isotypicSet_smul_mem
open Mathoverflow158540 renaming isotypicSubmodule -> xM
private lemma aJ {p} {d : Fin p → ℕ} (j : Fin p)
 (A : MX (Fin (d j)) (Fin (d j)) CC) (X : MX (zA d) (zA d) CC)
 (x y : zA d) :
 (ag j A*X-X*ag j A) x y = ∑ k:Fin (d j),(A (x j) k*X (update x j k) y -
   X x (update y j k)*A k (y j)):=by
 have r:(ag j A*X) x y =∑ k:Fin (d j),A (x j) k*X (update x j k) y:=by
  rw[mP3,←Finset.sum_subset (s₁:=univ.image (update x j)) (subset_univ _)]
  · rw[Finset.sum_image fun a _ b _ h=>by simpa using cF h j]
    refine sC rfl fun k _=>kA (· * _) ?_
    simp only[ag,zD];rw[prod_eq_single j]
    · simp
    · intro i _ c;simp[c,mA2]
    · intro o;exact fE (o (mU _))
  · intro z _ q
    have⟨i,c,hne⟩:∃ i≠j,x i≠z i:=by
     by_contra e;apply q;rw[mI];refine⟨z j,mU _,funext fun i => ?_⟩
     by_cases c:i=j
     · subst c;simp
     · rw[uN c];exact bK fun h=>e ⟨i,c,h⟩
    have l:(ag j A) x z=0 :=pY (mU i) (by simp[c,oN hne]);rw[l,zX]
 have u:(X*ag j A) x y =∑ k:Fin (d j),X x (update y j k)*A k (y j):=by
  rw[mP3,←Finset.sum_subset (s₁:=univ.image (update y j)) (subset_univ _)]
  · rw[Finset.sum_image fun a _ b _ h=>by simpa using cF h j]
    refine sC rfl fun k _=>kA (_ * ·) ?_
    simp only[ag,zD];rw[prod_eq_single j]
    · simp
    · intro i _ c;simp[c,mA2]
    · intro o;exact fE (o (mU _))
  · intro z _ q
    have⟨i,c,hne⟩:∃ i≠j,z i≠y i:=by
     by_contra e;apply q;rw[mI];refine⟨z j,mU _,funext fun i => ?_⟩
     by_cases c:i=j
     · subst c;simp
     · rw[uN c];exact bK fun h=>e ⟨i,c,nY h⟩
    have l:(ag j A) z y=0 :=pY (mU i) (by simp[c,oN hne]);rw[l,xZ2]
 rw[bA3,r,u,←sF2]
private def ak {m : ℕ} (a b : Fin m) :MX (Fin m) (Fin m) CC := I•(Matrix.single a a 1-Matrix.single
 b b 1)
private def al {m : ℕ} (a b : Fin m) :MX (Fin m) (Fin m) CC := I•(Matrix.single a b 1+Matrix.single
 b a 1)
private def aj {m : ℕ} (a b : Fin m) :MX (Fin m) (Fin m) CC := Matrix.single a b 1-Matrix.single b a
 1
private lemma aL {m : ℕ} (a b : Fin m) : ((ak a b)ᴴ = -ak a b∧(ak a b).trace=0) ∧ (a≠b→(al a b)ᴴ =
 -al a b∧(al a b).trace=0) ∧
 (a≠b→(aj a b)ᴴ = -aj a b∧(aj a b).trace=0):=by
 have e:∀{r s:Fin m},r≠s→(Matrix.single r s (1:CC)).trace=0:=fun{r s} h =>
  sZ fun i _=>by simp only[dG2,sG2,ite_eq_right_iff];exact fun⟨l,o⟩=>fE (h (l.trans o.symm))
 refine⟨⟨?_,by
  simp[ak,trace_sub]⟩,fun c=>⟨?_,by
  rw[al,trace_smul,trace_add,e c,e c.symm];simp⟩,fun c=>⟨?_,by simp[aj,trace_sub,e c,e c.symm]⟩⟩
 · simp[ak]
 · rw[al,jS,jA];simp[add_comm]
 · rw[aj,jB];simp
private lemma aO {p} {d : Fin p → ℕ} (j : Fin p) (a b : Fin (d j)) : ag j (ak a b)∈aF d j ∧ (a≠b →
 ag j (al a b)∈aF d j) ∧ (a≠b → ag j (aj a b)∈aF d j) := ⟨⟨ak a b,(aL a b).1.1,(aL a b).1.2,rfl⟩,
 fun h=>⟨al a b,((aL a b).2.1 h).1,((aL a b).2.1 h).2,rfl⟩, fun h=>⟨aj a b,((aL a b).2.2 h).1,((aL a
 b).2.2 h).2,rfl⟩⟩
private lemma cd {p} {d : Fin p → ℕ} (j : Fin p) (a b : Fin (d j))
 (X : MX (zA d) (zA d) CC) (x y : zA d) :
 (ag j (ak a b)*X-X*ag j (ak a b)) x y = I*(((if x j=a then 1 else 0)-(if x j=b then 1 else 0)) -
   ((if y j=a then 1 else 0)-(if y j=b then 1 else 0)))*X x y:=by
 rw[aJ]
 have e(k:Fin (d j)):ak a b (x j) k*X (update x j k) y =if k=x j then I*((if x j=a then 1 else
  0)-(if x j=b then 1 else 0)) *X x y else 0:=by
  by_cases c:k=x j
  · subst c;simp[ak,sG2,eq_comm,aX]
  · rw[iN c];refine mul_eq_zero_of_left ?_ _;simp only[ak,sA3,bA3,sG2,qM]
    rw[iN (fun h=>c (h.2.symm.trans h.1)),iN (fun h=>c (h.2.symm.trans h.1))];simp
 have i(k:Fin (d j)):X x (update y j k)*ak a b k (y j) =if k=y j then I*((if y j=a then 1 else
  0)-(if y j=b then 1 else 0)) *X x y else 0:=by
  by_cases c:k=y j
  · subst c;simp[ak,sG2,eq_comm];ring
  · rw[iN c];refine mP2 _ ?_;simp only[ak,sA3,bA3,sG2,qM]
    rw[iN (fun h=>c (h.1.symm.trans h.2)),iN (fun h=>c (h.1.symm.trans h.2))];simp
 simp only[sF2,e,i,sum_ite_eq',mU,↓reduceIte];ring
private lemma dg {p} {d : Fin p → ℕ} (j : Fin p) {a b : Fin (d j)} (e : a ≠ b)
 (X : MX (zA d) (zA d) CC) (x y : zA d) :
 (ag j (al a b)*X-X*ag j (al a b)) x y = I*((if x j=a then X (update x j b) y else if x j=b then X
  (update x j a) y else 0) - (if y j=b then X x (update y j a)
   else if y j=a then X x (update y j b) else 0)):=by
 rw[aJ,sF2];have u:∑ k,al a b (x j) k*X (update x j k) y =I*(if x j=a then X (update x j b) y
   else if x j=b then X (update x j a) y else 0):=by
  by_cases h:x j=a
  · rw[iP h,sG b]
    · simp[al,h,e]
    · intro k _ r;simp only[al,h,sA3,aA2,sG2,qM]
      split_ifs<;>first | contradiction | (exfalso;tauto) | simp
    · intro c;exact fE (c (mU _))
  · rw[iN h];by_cases i:x j=b
    · rw[iP i,sG a]
      · simp[al,i,e]
      · intro k _ q;simp only[al,i,sA3,aA2,sG2,qM]
        split_ifs<;>first | contradiction | (exfalso;tauto) | simp
      · intro c;exact fE (c (mU _))
    · rw[iN i,xZ2];exact sZ fun k _=>by
       simp only[al,sA3,aA2,sG2,qM]
       split_ifs<;>first | (exfalso;tauto) | simp
 have v:∑ k,X x (update y j k)*al a b k (y j) =I*(if y j=b then X x (update y j a)
   else if y j=a then X x (update y j b) else 0):=by
  by_cases o:y j=b
  · rw[iP o,sG a]
    · simp[al,o,e,mul_comm]
    · intro k _ q;simp only[al,o,sA3,aA2,sG2,qM]
      split_ifs<;>first | contradiction | (exfalso;tauto) | simp
    · intro c;exact fE (c (mU _))
  · rw[iN o];by_cases l:y j=a
    · rw[iP l,sG b]
      · simp[al,l,e,mul_comm]
      · intro k _ r;simp only[al,l,sA3,aA2,sG2,qM]
        split_ifs<;>first | contradiction | (exfalso;tauto) | simp
      · intro c;exact fE (c (mU _))
    · rw[iN l,xZ2];exact sZ fun k _=>by
       simp only[al,sA3,aA2,sG2,qM]
       split_ifs<;>first | (exfalso;tauto) | simp
 rw[u,v,←xB]
private lemma ce {p} {d : Fin p → ℕ} (j : Fin p) {a b : Fin (d j)} (e : a ≠ b)
 (X : MX (zA d) (zA d) CC) (x y : zA d) :
 (ag j (aj a b)*X-X*ag j (aj a b)) x y = (if x j=a then X (update x j b) y else if x j=b then -X
  (update x j a) y else 0) - (if y j=b then X x (update y j a)
   else if y j=a then -X x (update y j b) else 0):=by
 rw[aJ,sF2];congr 1
 · by_cases h:x j=a
   · rw[iP h,sG b]
     · simp[aj,h,e]
     · intro k _ r;simp only[aj,h,bA3,sG2]
       split_ifs<;>first | contradiction | (exfalso;tauto) | simp
     · intro c;exact fE (c (mU _))
   · rw[iN h];by_cases i:x j=b
     · rw[iP i,sG a]
       · simp[aj,i,e]
       · intro k _ q;simp only[aj,i,bA3,sG2]
         split_ifs<;>first | contradiction | (exfalso;tauto) | simp
       · intro c;exact fE (c (mU _))
     · rw[iN i];exact sZ fun k _=>by
        simp only[aj,bA3,sG2]
        split_ifs<;>first | (exfalso;tauto) | simp
 · by_cases o:y j=b
   · rw[iP o,sG a]
     · simp[aj,o,e]
     · intro k _ q;simp only[aj,o,bA3,sG2]
       split_ifs<;>first | contradiction | (exfalso;tauto) | simp
     · intro c;exact fE (c (mU _))
   · rw[iN o];by_cases l:y j=a
     · rw[iP l,sG b]
       · simp[aj,l,e]
       · intro k _ r;simp only[aj,l,bA3,sG2]
         split_ifs<;>first | contradiction | (exfalso;tauto) | simp
       · intro c;exact fE (c (mU _))
     · rw[iN l];exact sZ fun k _=>by
        simp only[aj,bA3,sG2]
        split_ifs<;>first | (exfalso;tauto) | simp
private lemma dh {p} {d : Fin p → ℕ} (W : ∀ i, 1 ≤ d i)
 {L : SM RR (MX (zA d) (zA d) CC)} (j : Fin p)
 (D : ∀ G ∈ aF d j, ∀ X ∈ L, G * X - X * G ∈ L)
 {X : MX (zA d) (zA d) CC} (V : X ∈ L) :
 xH j X∈L:=by
 let C:MX (Fin (d j)) (Fin (d j)) CC→MX (zA d) (zA d) CC →
  MX (zA d) (zA d) CC:=fun A Y =>
  let G:=ag j A;G*(G*Y-Y*G)-(G*Y-Y*G)*G
 have ac:(d j:CC)≠0:=Z2 (by have:=W j;omega)
 let Xd:MX (zA d) (zA d) CC :=
  X+((4*(d j:RR))⁻¹)•∑ a:Fin (d j),∑ b:Fin (d j),C (ak a b) X
 have O:Xd∈L:=L.add_mem V (L.smul_mem _ (L.sum_mem fun a _ =>
  L.sum_mem fun b _=>D _ (aO j a b).1 _ (D _ (aO j a b).1 X V)))
 have P x y:Xd x y=if x j=y j then X x y else 0:=by
  simp only[Xd,C,aA2,sA3,uA,cd,rS];by_cases h:x j=y j
  · simp[h]
  · let z:Fin (d j)→Fin (d j)→CC:=fun a b =>
     ((if x j=a then 1 else 0)-(if x j=b then 1 else 0)) - ((if y j=a then 1 else 0)-(if y j=b then
      1 else 0))
    let e (a:Fin (d j)):CC:=(if x j=a then 1 else 0)-(if y j=a then 1 else 0)
    have F:∑ a,e a=0∧∑ a,e a*e a=2:=⟨by simp[e],by
     have J a:e a*e a=(if x j=a then 1 else 0)+(if y j=a then 1 else 0):=by
      by_cases p:x j=a;· simp[e,p,show y j≠a from fun q=>h (p.trans q.symm)]
      by_cases q:y j=a<;>simp[e,p,q]
     simp_rw[J];norm_num[sD]⟩
    have U:∑ a,∑ b,I*z a b*(I*z a b*X x y) = -(4*(d j:CC))*X x y:=by
     have ht a b:I*z a b*(I*z a b*X x y) = -(X x y)*(e a*e a+e b*e b-2*(e a*e b)):=by
      dsimp only[z,e];linear_combination (z a b*z a b*X x y)*I_sq
     have H a:∑ b,(e a*e a+e b*e b-2*(e a*e b)) =(d j:CC)*(e a*e a)+2:=by
      rw[sF2,sD,sK3,cU,kF,nU,←fU,←fU,F.1,F.2];ring
     simp_rw[ht,←fU,H,sD,←fU,F.2,sK3,cU,kF,nU];ring
    dsimp only[z] at U;rw[iN h,U];push_cast;field_simp;ring
 let Xp:MX (zA d) (zA d) CC :=
  Xd+((4*(d j:RR))⁻¹) •∑ a:Fin (d j),∑ b∈uV.erase a,C (al a b) Xd
 have Z:Xp∈L:=L.add_mem O (L.smul_mem _ (L.sum_mem fun a _ =>
  L.sum_mem fun b K=>by
   have l:a≠b:=(nM K).symm;exact D _ ((aO j a b).2.1 l) _ (D _ ((aO j a b).2.1 l) Xd O)))
 have a1:Xp=xH j X:=by
  ext x y;have aa:∀ a:Fin (d j),∀ b∈uV.erase a,C (al a b) Xd x y =if x j=y j then
     if x j=a then -2*(X x y-X (update x j b) (update y j b))
     else if x j=b then -2*(X x y-X (update x j a) (update y j a))
     else 0
    else 0:=fun a b K=>by
   have l:a≠b:=(nM K).symm;simp only[C,dg j l,P];by_cases o:x j=y j
   · rw[iP o];by_cases r:x j=a
     · have v:y j=a:=o.symm.trans r;have M:update x j a=x:=by rw[←r,uQ]
       have N:update y j a=y:=(by rw[←v,uQ]);simp only[r,v,l,l.symm,uS,uD,↓reduceIte];rw[M,N]
       linear_combination 2*(X x y-X (update x j b) (update y j b)) *I_sq
     · by_cases u:x j=b
       · have w:y j=b:=o.symm.trans u;have M:update x j b=x:=by rw[←u,uQ]
         have N:update y j b=y:=(by rw[←w,uQ]);simp only[u,w,l,l.symm,uS,uD,↓reduceIte];rw[M,N]
         linear_combination 2*(X x y-X (update x j a) (update y j a)) *I_sq
       · have v:y j≠a:=(fun h=>r (o.trans h));have w:y j≠b:=fun h=>u (o.trans h)
         simp only[r,u,v,w,↓reduceIte,bS2,xZ2]
   · rw[iN o]
     by_cases r:x j=a<;>by_cases u:x j=b <;> by_cases v:y j=a<;>by_cases w:y j=b
     all_goals first | exact fE (o (r.trans v.symm)) |
      exact fE (o (u.trans w.symm)) |
      exact fE (l (r.symm.trans u)) |
      exact fE (l (v.symm.trans w)) |
      simp only[r,u,v,w,l,l.symm,uS,uD,↓reduceIte]
      repeat (split_ifs<;>first | (exfalso;tauto) | skip)
      ring
  simp only[Xp,aA2,sA3,uA,rS,xH,P];rw[sC rfl fun a _=>sC rfl (aa a)]
  by_cases o:x j=y j
  · simp only[iP o]
    have ab:∑ a:Fin (d j),∑ b∈uV.erase a,(if x j=a then -2*(X x y-X (update x j b) (update y j b))
     else if x j=b then -2*(X x y-X (update x j a) (update y j a)) else 0) = -4*((d j:CC)*X x y -
      ∑ c:Fin (d j),X (update x j c) (update y j c)):=by
     rw[←aQ _ _ (mU (x j))]
     have H:∑ b∈uV.erase (x j),(if x j=x j then -2*(X x y-X (update x j b) (update y j b)) else if x
      j=b then -2*(X x y-X (update x j (x j)) (update y j (x j))) else 0) =∑ b∈uV.erase (x j),(-2*(X
      x y-X (update x j b) (update y j b))) :=sC rfl fun b _=>iP rfl
     have J:∑ a∈uV.erase (x j),∑ b∈uV.erase a,(if x j=a then -2*(X x y-X (update x j b) (update y j
      b)) else if x j=b then -2*(X x y-X (update x j a) (update y j a)) else 0) =∑ a∈uV.erase (x
      j),(-2*(X x y-X (update x j a) (update y j a))) :=
      sC rfl fun a ha=>by
       have E:x j≠a:=(nM ha).symm;rw[sG (x j)]
       · simp[E]
       · intro b _ ad;simp[E,ad.symm]
       · intro hc;exact fE (hc (wE ⟨E,mU _⟩))
     have a2:X (update x j (x j)) (update y j (x j))=X x y:=(by rw[uQ,o,uQ]);rw[H,J,←sD]
     conv_rhs=>rw[←aQ _ _ (mU (x j)),a2]
     simp only[←dX,sF2,←fU,sK3,cD (mU (x j)),cU,kF,nU,Nat.cast_sub (W j),Nat.cast_one];ring
    rw[ab];push_cast;field_simp;ring
  · simp[o]
 exact a1▸Z
private lemma di {p} {d : Fin p → ℕ} (c : ∀ i, 1 ≤ d i)
 (j : Fin p) (X : MX (zA d) (zA d) CC) :
 xH j (xH j X)=xH j X:=by
 have a:(d j:CC)≠0:=Z2 (by have:=c j;omega)
 ext x y;by_cases h:x j=y j
 · simp only[xH,h,uS,↓reduceIte,uD,sK3,cU,kF,nU,←aX,iV a,oX]
 · simp[xH,h]
private lemma bw {p} {d : Fin p → ℕ} (j k : Fin p) (X : MX (zA d) (zA d) CC) :
 xH j (xH k X)=xH k (xH j X):=by
 by_cases c:j=k
 · subst c;rfl
 · ext x y
   by_cases e:x j=y j<;>by_cases h:x k=y k
   · simp only[xH,e,h,uN (nY c),uN c,↓reduceIte,←fU];rw[sC3,mul_left_comm]
     refine kA ((d k:CC)⁻¹ * ·) (kA ((d j:CC)⁻¹ * ·) (sC rfl fun a _=>sC rfl fun b _ => ?_))
     have i:update (update x j b) k a =update (update x k a) j b:=update_comm c b a x
     have l:update (update y j b) k a =update (update y k a) j b:=update_comm c b a y;rw[i,l]
   · simp[xH,e,h,uN (nY c)]
   · simp[xH,e,h,uN c]
   · simp[xH,e,h]
private lemma eL {p} {d : Fin p → ℕ} {j : Fin p}
 (h : d j = 1) (X : MX (zA d) (zA d) CC) :
 xH j X=X:=by
 ext x y;have c:x j=y j:=fX (by omega)
 have e:(uV:FS (Fin (d j)))={x j}:=by ext a;simp only[mU,mS,true_iff];exact fX (by omega)
 have i:update x j (x j)=x:=uQ j x;have l:update y j (x j)=y:=by rw[c];exact uQ j y
 simp only[xH,iP c,e,sum_singleton,i,l,h,Nat.cast_one,inv_one,oX]
private noncomputable def ap {p} {d : Fin p → ℕ} (S : FS (Fin p)) : List (Fin p)→MX (zA d)
 (zA d) CC→MX (zA d) (zA d) CC
 | [],X=>X
 | j :: l,X =>
  let Y:=ap S l X
  if j∈S then Y-xH j Y else xH j Y
private lemma cg {p} {d : Fin p → ℕ} (o : ∀ i, 1 ≤ d i)
 {L : SM RR (MX (zA d) (zA d) CC)}
 (N : ∀ X ∈ L, Xᴴ = -X)
 (F : ∀ (j : Fin p), ∀ G ∈ aF d j, ∀ X ∈ L, G * X - X * G ∈ L)
 {X : MX (zA d) (zA d) CC} (hX : X ∈ L) :
 ∃ f:FS (Fin p)→MX (zA d) (zA d) CC,(∀ S∈(zH d).powerset,f S∈L∧f S∈iT d S)
  ∧
  X=∑ S∈(zH d).powerset,f S:=by
 have v:∀ k (U V:MX (zA d) (zA d) CC),
  xH k (U-V)=xH k U-xH k V:=fun k U V=>by
  ext x y;by_cases h:x k=y k<;>simp[xH,h,sum_sub_distrib,xB]
 have E k:xH k (0:MX (zA d) (zA d) CC)=0:=by ext;simp[xH]
 have O(A:FS (Fin p)):A⊆zH d→∀ Y∈L,∃ f:FS (Fin p)→MX (zA d) (zA d) CC,(∀
  S∈A.powerset,f S∈L∧(∀ j∈S,xH j (f S)=0) ∧(∀ j∈A\S,xH j (f S)=f S)) ∧Y=∑
  S∈A.powerset,f S:=by
  refine Finset.induction_on A (fun _ Y hY=>⟨fun _=>Y,by simp[hY],by simp⟩) ?_
  intro j A l ih M Y hY;obtain⟨g,K,rfl⟩:=ih ((subset_insert j A).trans M) Y hY
  let f:FS (Fin p)→MX (zA d) (zA d) CC:=fun S =>
   if j∈S then g (S.erase j)-xH j (g (S.erase j)) else xH j (g S)
  refine⟨f,fun S hS => ?_,?_⟩
  · have H:=yP2 hS;by_cases c:j∈S
    · have Z:S.erase j∈A.powerset:=wP fun k a =>
       (N1 (H (oM a))).resolve_left (nM a)
      obtain⟨q,w,z⟩:=K _ Z
      refine⟨by simpa[f,c] using L.sub_mem q (dh o j (F j) q),fun k a => ?_,fun k a => ?_⟩
      · simp only[f,iP c];by_cases e:k=j
        · subst e;rw[v,di o k,bS2]
        · rw[v,bw k j,w k (wE ⟨e,a⟩),E,bZ]
      · obtain⟨C,r⟩:=yD2 a;have e:k≠j:=fun h=>r (h▸c)
        simp only[f,iP c];rw[v,bw k j,z k (wD2 ⟨rL3 (N1 C) e,fun h=>r (oM h)⟩)]
    · have W:S∈A.powerset:=wP fun k a =>
       (N1 (H a)).resolve_left fun h=>c (h▸a)
      obtain⟨q,w,z⟩:=K S W
      refine⟨by simpa[f,c] using dh o j (F j) q,fun k a=>by simp only[f,iN c];rw[bw k j,w k a,E],
       fun k a => ?_⟩
      obtain⟨C,r⟩:=yD2 a;simp only[f,iN c];by_cases e:k=j
      · subst e;exact di o k (g S)
      · rw[bw k j,z k (wD2 ⟨rL3 (N1 C) e,r⟩)]
  · rw[Finset.powerset_insert,Finset.sum_union (D2 fun S hS hi=>by
     obtain⟨T,_,rfl⟩:=I1 hi;exact l (yP2 hS (mH j T)))]
    have h1:∑ S∈A.powerset,f S=∑ S∈A.powerset,xH j (g S) :=sC rfl fun S hS=>iN fun h=>l
     (yP2 hS h)
    have h2:∑ S∈A.powerset.image (insert j),f S =∑ S∈A.powerset,(g S-xH j (g S)):=by
     rw[Finset.sum_image fun S1q h1q S2q h2q he=>by
      have D:j∉S1q:=(fun h=>l (yP2 h1q h));have n2:j∉S2q:=fun h=>l (yP2 h2q h)
      simpa[eI2 D,eI2 n2] using kA (fun T=>T.erase j) he]
     exact sC rfl fun S hS=>by
      have D:j∉S:=(fun h=>l (yP2 hS h));simp[f,eI2 D]
    rw[h1,h2,←sD];exact sC rfl fun _ _=>by abel
 obtain⟨f,u,P⟩:=O (zH d) (Finset.Subset.refl _) X hX
 refine⟨f,fun S hS=>⟨(u S hS).1,N _ (u S hS).1,(u S hS).2.1,fun j c => ?_⟩,P⟩
 by_cases J:j∈zH d
 · exact(u S hS).2.2 j (wD2 ⟨J,c⟩)
 · simp only[zH,mF,mU,tA2] at J;exact eL (by have:=o j;omega) (f S)
private lemma eM {m : ℕ} {K : SM RR (MX (Fin m) (Fin m) CC)}
 (ab : ∀ G : MX (Fin m) (Fin m) CC, Gᴴ = -G → G.trace = 0 → ∀ X ∈ K, G * X - X * G ∈ K)
 {a b : Fin m} (b0 : a ≠ b) (O : ak a b ∈ K)
 {Y : MX (Fin m) (Fin m) CC} (hY : Yᴴ = -Y) (aa : Y.trace = 0) :
 Y∈K:=by
 have D(u v w z:Fin m):Matrix.single u v (1:CC)*Matrix.single w z 1=if v=w then Matrix.single u z 1
  else 0:=by
   by_cases h:v=w;· subst h;simp
   · simp[h]
 have U {u v:Fin m} (h:u≠v):=(aL u v).2.1 h;have l {u v:Fin m} (h:u≠v):=(aL u v).2.2 h
 have o:∀(A B C:MX (Fin m) (Fin m) CC) (r:RR),A*B-B*A=(r:CC)•C → r≠0→Aᴴ = -A→A.trace=0 →
  B∈K→C∈K:=fun A B C r he hr hAc hAt hB=>by
  have hm:r•C∈K:=by change(r:CC)•C∈K;exact he▸ab A hAc hAt B hB
  simpa[sS2,iV hr] using K.smul_mem r⁻¹ hm
 have a1:∀{u v w:Fin m},u≠v→v≠w→u≠w → ak u v∈K → ak v w∈K :=fun{u v w} huv hvw huw hD=>by
   have aB:al v w∈K:=o (aj v w) (ak u v) (al v w) 1 (by
    simp only[aj,ak,al,mS2,sU,bX,xB,D,hvw,hvw.symm,huv,huv.symm,huw,huw.symm,↓reduceIte,bZ,zero_sub,
     gS,sZ4]
    ext i j;push_cast;simp only[bA3,nA2,sA3,aA2,qM];ring) (by norm_num)
    (l hvw).1 (l hvw).2 hD
   exact o (aj v w) (al v w) (ak v w) 2 (by
    simp only[aj,al,ak,mS2,sU,bX,xB,dX,xD2,D,hvw,hvw.symm,↓reduceIte,sS2]
    ext i j;push_cast;simp only[bA3,aA2,sA3,zA2,qM];ring) (by norm_num) (l hvw).1 (l hvw).2 aB
 have aA:∀{u v:Fin m},u≠v → ak u v∈K → al u v∈K∧aj u v∈K :=fun{u v} huv hD =>
   ⟨o (aj u v) (ak u v) (al u v) (-2) (by
    simp only[aj,ak,al,mS2,sU,bX,xB,D,huv,huv.symm,↓reduceIte,sS2]
    ext i j;push_cast;simp only[bA3,aA2,sA3,zA2,qM];ring) (by norm_num) (l huv).1 (l huv).2 hD,
    o (al u v) (ak u v) (aj u v) 2 (by
     simp only[al,ak,aj,mS2,sU,dX,xD2,bX,xB,D,huv,huv.symm,↓reduceIte]
     ext i j;push_cast;simp only[bA3,aA2,sA3,zA2,sG2,qM];by_cases Z:u=i∧v=j
     · rcases Z with ⟨rfl,rfl⟩;simp[huv,huv.symm];norm_num
     · by_cases g2:v=i∧u=j
       · rcases g2 with ⟨rfl,rfl⟩;simp[huv,huv.symm];norm_num
       · simp[Z,g2]) (by norm_num) (U huv).1 (U huv).2 hD⟩
 have J:∀{x y},ak x y∈K → ak y x∈K:=fun{x y} h =>
  (show ak y x = -ak x y by ext i j;simp[ak];ring)▸K.neg_mem h
 have M(u:Fin m):ak u a∈K:=by
  by_cases V:u=a
  · subst V;exact(show ak u u=0 by simp[ak])▸K.zero_mem
  · by_cases W:u=b
    · exact W▸J O
    · exact J (a1 b0.symm (nY V) (nY W) (J O))
 have P:∀{u v:Fin m},u≠v → al u v∈K∧aj u v∈K:=fun{u v} huv =>
  aA huv ((show ak u v=ak u a-ak v a by ext i j;simp[ak];ring) ▸K.sub_mem (M u) (M v))
 have a2:Y=(∑ u:Fin m,(Y u u).im•ak u a) +(1/2:RR)•∑ u:Fin m,∑ v∈uV.erase u,
   ((Y u v).im•al u v+(Y u v).re•aj u v):=xE fun i j=>by
  have N u v:Y v u = -star (Y u v):=by
   have:=cF (cF hY u) v
   simp only[cT,nA2] at this;simpa using kA star this
  by_cases c:i=j
  · subst c
    have h0:(Y i i).re=0:=by have:=kA Complex.re (N i i);simp[RCLike.star_def] at this;linarith
    have bb:∑ u:Fin m,(Y u u).im=0:=by have:=kA Complex.im aa;rwa [trace,Complex.im_sum] at this
    have ac:∀ u:Fin m,∀ v∈uV.erase u,((Y u v).im•al u v+(Y u v).re•aj u v) i i=0:=fun u v e=>by
     have H:=nM e;have n1 : ¬(u=i∧v=i):=fun q=>H (q.2.trans q.1.symm)
     have n2 : ¬(v=i∧u=i):=(fun q=>H (q.1.trans q.2.symm));simp[al,aj,n1,n2]
    have ad:(∑ u:Fin m,∑ v∈uV.erase u,((Y u v).im•al u v+(Y u v).re•aj u v)) i i=0:=by
     rw[uA];exact sZ fun u _ =>(uA i i _ _).trans (sZ (ac u))
    rw[aA2,sA3,ad,sZ4,dZ,uA];simp only[sA3,ak,rS,qM,bA3,sG2,and_self,xB,sF2]
    have H:∑ u:Fin m,((Y u u).im:CC)*(I*if u=i then 1 else 0) =((Y i i).im:CC)*I:=by simp
    have h2:∑ u:Fin m,((Y u u).im:CC)*(I*if a=i then 1 else 0)=0:=by rw[←uF,←rU,bb,ofReal_zero,zX]
    rw[H,h2,bZ];apply kX2<;>simp[h0]
  · have b1(u:Fin m):((Y u u).im•ak u a) i j=0:=by
     have:∀ z:Fin m,¬(z=i∧z=j):=fun _ q=>c (q.1.symm.trans q.2);simp[ak,this]
    have ba(u:Fin m):∑ v∈uV.erase u,((Y u v).im•al u v+(Y u v).re•aj u v) i j =if u=i then Y i j
     else if u=j then Y i j else 0:=by
     by_cases E:u=i
     · rw[iP E,E,sG j (fun v _ e=>by rw[aA2,sA3,sA3,al,aj];simp[e,c])
        (fun h=>fE (h (wE ⟨nY c,mU j⟩)))]
       simp only[al,aj,aA2,bA3,sA3,sG2,rS,qM,c,nY c,and_self,↓reduceIte];apply
        kX2<;>simp[mul_re,mul_im]
     · rw[iN E];by_cases F:u=j
       · rw[iP F,F,sG i (fun v _ e=>by rw[aA2,sA3,sA3,al,aj];simp[e,nY c])
          (fun h=>fE (h (wE ⟨c,mU i⟩)))]
         have hr:(Y j i).re = -(Y i j).re:=by simpa[RCLike.star_def] using kA Complex.re (N i j)
         have b2:(Y j i).im=(Y i j).im:=by simpa[RCLike.star_def] using kA Complex.im (N i j)
         simp only[al,aj,aA2,bA3,sA3,sG2,rS,qM,c,nY c,and_self,↓reduceIte,hr,b2]
         apply kX2<;>simp[mul_re,mul_im]
       · rw[iN F];exact sZ fun v _=>by rw[aA2,sA3,sA3,al,aj];simp[E,F]
    have an:(∑ u:Fin m,∑ v∈uV.erase u,((Y u v).im•al u v+(Y u v).re•aj u v)) i j =
     ∑ u:Fin m,if u=i then Y i j else if u=j then Y i j else 0:=by
     rw[uA];exact sC rfl fun u _=>(uA i j _ _).trans (ba u)
    rw[aA2,uA,sZ fun u _=>b1 u,zR,sA3,an];change _=((1/2:RR):CC)*_
    rw[←aQ _ _ (mU i), ←aQ _ _ (wE ⟨nY c,mU j⟩),sZ fun u hu=>by
      rw[iN (nM (oM hu)),iN (nM hu)]]
    simp only[↓reduceIte,iN (nY c),dZ];push_cast;ring
 rw[a2];exact K.add_mem (K.sum_mem fun u _=>K.smul_mem _ (M u))
  (K.smul_mem _ (K.sum_mem fun u _=>K.sum_mem fun v e =>
   K.add_mem (K.smul_mem _ (P (nM e).symm).1) (K.smul_mem _ (P (nM e).symm).2)))
private lemma ch {p} {d : Fin p → ℕ} {j : Fin p} {S : FS (Fin p)}
 (A : MX (Fin (d j)) (Fin (d j)) CC) (q : Aᴴ = -A)
 {Z : MX (zA d) (zA d) CC} (e : Z ∈ iT d (insert j S)) :
 ag j A*Z-Z*ag j A∈iT d (insert j S):=by
 set C:=ag j A*Z-Z*ag j A;have o:(ag j A)ᴴ = -ag j A:=by
  ext x y;simp only[cT,nA2,ag,zD];rw[←mQ _ _ (mU j), ←mQ _ _ (mU j),star_mul,rD,map_prod]
  simp only[↓reduceDIte];have E:(starRingEnd CC) (A (y j) (x j)) = -A (x j) (y j):=by
   simpa[conjTranspose_apply] using cF (cF q (x j)) (y j)
  have w:(∏ i∈uV.erase j,(starRingEnd CC) ((if h:i=j then h▸A else 1) (y i) (x i))) =∏ i∈uV.erase
   j,(if h:i=j then h▸A else 1) (x i) (y i) :=
   pC rfl fun i F=>by
    have u:i≠j:=nM F;split_ifs with h
    · exact fE (u h)
    · simp[mA2,eq_comm]
  rw[E,w];ring
 have l:∀ k≠j,xH k C =ag j A*xH k Z-xH k Z*ag j A :=
  fun k a=>by
   ext x y;simp only[C,aJ,xH,uN a];by_cases c:x k=y k
   · simp only[iP c,fU,uF,xB,sF2]
     have z r s:update (update x k s) j r =update (update x j r) k s:=update_comm a s r x
     have D r s:update (update y k s) j r =update (update y j r) k s:=update_comm a s r y;congr 1
     · rw[sC3];exact sC rfl fun r _ =>sC rfl fun s _=>by rw[z,uN (nY a)];ring
     · rw[sC3];exact sC rfl fun r _ =>sC rfl fun s _=>by rw[D,uN (nY a)];ring
   · simp[c]
 refine⟨by simp only[C,jB,jM,o,e.1,mN2,nM2,gN,neg_sub],fun k c => ?_,fun k c => ?_⟩
 · rcases N1 c with rfl|v
   · ext x y;by_cases h:x k=y k
     · simp only[xH,iP h,C,aJ,uD,uS,sF2];rw[sC3];simp[mul_comm,sub_self]
     · simp[xH,h]
   · by_cases a:k=j
     · subst a;ext x y;by_cases h:x k=y k
       · simp only[xH,iP h,C,aJ,uD,uS,sF2];rw[sC3];simp[mul_comm,sub_self]
       · simp[xH,h]
     · rw[l k a,e.2.1 k (mJ2 v)];simp
 · have a:k≠j:=(fun h=>c (h▸mH j S));rw[l k a,e.2.2 k c]
private lemma dj {p} {d : Fin p → ℕ} (E : ∀ i, 1 ≤ d i) {j : Fin p}
 {S : FS (Fin p)} (l : j ∉ S) (a b : Fin (d j)) {Z : MX (zA d) (zA d) CC}
 (w : Z ∈ iT d (insert j S)) (c e : CC) (D : star c = c * e) (hε : e * e = 1) :
 (of fun x y:zA d=>if x j=y j then c*(Z (update x j a) (update y j b) +
   e*Z (update x j b) (update y j a)) else 0)∈iT d S:=by
 have z u v:star (Z v u) = -Z u v:=by simpa[conjTranspose_apply] using cF (cF w.1 u) v
 let Fm:MX (zA d) (zA d) CC:=of fun x y=>if x j=y j then
  c*(Z (update x j a) (update y j b) +e*Z (update x j b) (update y j a)) else 0
 have A:∀ k,k≠j → xH k Fm=of fun x y=>if x j=y j then
  c*(xH k Z (update x j a) (update y j b) +e*xH k Z (update x j b) (update
   y j a)) else 0 :=
  fun k o=>by
   ext x y
   by_cases q:x k=y k<;>by_cases l:x j=y j
   · simp only[xH,Fm,fA,q,l,uN (nY o),uN o,↓reduceIte,←fU,sD]
     simp_rw[fun(u:zA d) r s=>update_comm o r s u];ring
   · simp[xH,Fm,q,l,uN (nY o)]
   · simp[xH,q,l,uN o]
   · simp[xH,q,l]
 refine⟨?_,fun k q => ?_,fun k q => ?_⟩
 · ext x y;simp only[cT,nA2,fA];by_cases l:x j=y j
   · rw[iP l.symm,iP l,star_mul,star_add,star_mul,z (update x j b) (update y j a),z (update x j a)
      (update y j b),D]
     have hεs:e*star e=1:=by rcases mul_self_eq_one_iff.mp hε with rfl|rfl<;>simp
     linear_combination -(c*Z (update x j a) (update y j b))*hεs
   · simp[l,nY l]
 · change xH k Fm=0;rw[A k (fun h=>l (h▸q)),w.2.1 k (mJ2 q)];ext;simp
 · by_cases o:k=j
   · subst o;ext x y;by_cases h:x k=y k
     · have C:(d k:CC)≠0:=Z2 (by have:=E k;omega)
       simp only[xH,fA,h,uS,uD,↓reduceIte,sK3,cU,kF,nU, ←aX,iV C,oX]
     · simp[xH,h]
   · change xH k Fm=Fm;rw[A k o,w.2.2 k (by simp[o,q])]
private lemma eQ {p} {d : Fin p → ℕ} {j : Fin p} {L : SM RR (MX (zA d) (zA d) CC)}
 (D : ∀ j, ∀ G ∈ aF d j, ∀ X ∈ L, G * X - X * G ∈ L)
 {Z : MX (zA d) (zA d) CC} (E : Z ∈ L)
 {a b : Fin (d j)} (c : a ≠ b) :
 (of fun x y:zA d =>
  if x j=a∧y j=a then Z x y-Z (update x j b) (update y j b)
  else if x j=b∧y j=b then -(Z (update x j a) (update y j a)-Z x y)
  else 0)∈L:=by
 let e:MX (Fin (d j)) (Fin (d j)) CC→MX (zA d) (zA d) CC →
  MX (zA d) (zA d) CC:=fun A W =>
  ag j A*W-W*ag j A
 have r:∀{W},W∈L→e (aj a b) W∈L :=fun w=>D j _ ((aO j a b).2.2 c) _ w
 have q:∀{W},W∈L→e (ak a b) W∈L :=fun w=>D j _ (aO j a b).1 _ w
 let U1:=e (aj a b) Z;let P1:=e (ak a b) (e (ak a b) (U1+e (ak a b) (e (ak a b) U1)))
 let Q1:=(-1/24:RR)•e (aj a b) P1
 have N:Q1∈L:=L.smul_mem _ (r (q (q (L.add_mem (r E) (q (q (r E)))))))
 have M(W:MX (zA d) (zA d) CC) u v:e (ak a b) (e (ak a b) W) u v = -((((if u j=a then
  (1:CC) else 0)-(if u j=b then 1 else 0)) - ((if v j=a then 1 else 0)-(if v j=b then 1 else
  0)))^2)*W u v:=by
   simp only[e,cd]
   linear_combination ((((if u j=a then (1:CC) else 0)-(if u j=b then 1 else 0)) - ((if v j=a then 1
    else 0)-(if v j=b then 1 else 0)))^2*W u v)*I_sq
 have O u v:P1 u v =if u j=a∧v j=b then (12:CC)*(Z (update u j b) v-Z u (update v j a)) else if u
  j=b∧v j=a then (12:CC)*(Z u (update v j b)-Z (update u j a) v) else 0:=by
  simp only[P1,M,aA2,U1,e,ce j c]
  by_cases F:u j=a<;>by_cases H:u j=b <;> by_cases J:v j=a<;>by_cases K:v j=b
  all_goals first | exact fE (c (F.trans H.symm)) |
   exact fE (c (J.trans K.symm)) |
   (simp only[F,H,J,K,c,c.symm,↓reduceIte,and_self,and_false, false_and];ring)
 suffices hQ1:Q1=of fun x y:zA d =>
  if x j=a∧y j=a then Z x y-Z (update x j b) (update y j b)
  else if x j=b∧y j=b then -(Z (update x j a) (update y j a)-Z x y)
  else 0 from hQ1▸N
 ext x y;rw[fA];simp only[Q1,e,sA3,rS,ce j c,O,uS,uD];by_cases l:x j=a
 · by_cases h:y j=a
   · have z:update x j a=x:=(by rw[←l,uQ]);have C:update y j a=y:=by rw[←h,uQ]
     simp only[l,h,c,c.symm,z,C,and_self,↓reduceIte];norm_num;ring
   · by_cases i:y j=b<;>simp[l,h,i,c,c.symm]
 · by_cases o:x j=b
   · by_cases i:y j=b
     · have z:update x j b=x:=(by rw[←o,uQ]);have C:update y j b=y:=by rw[←i,uQ]
       simp only[o,i,c,c.symm,z,C,and_self,↓reduceIte];norm_num;ring
     · by_cases h:y j=a<;>simp[o,h,i,c,c.symm]
   · by_cases h:y j=a
     · simp[l,o,h,c.symm]
     · by_cases i:y j=b<;>simp[l,o,h,i]
private lemma eR {p} {d : Fin p → ℕ} (j : Fin p) (e : Fin (d j))
 {Y : MX (zA d) (zA d) CC} (D : xH j Y = 0)
 (H : (d j : CC) ≠ 0) :
 Y=(∑ c:Fin (d j),of fun x y:zA d =>
  (-I)*ak c e (x j) (y j) * ((2:CC)⁻¹*(Y (update x j c) (update y j c) + Y (update x j c) (update y
   j c)))) +
  (1/2:RR)•∑ r:Fin (d j),∑ s∈uV.erase r, ((of fun x y:zA d =>
    (-I)*al r s (x j) (y j) * ((2:CC)⁻¹*(Y (update x j r) (update y j s) + Y (update x j s) (update
     y j r)))) +
    (of fun x y:zA d =>
     (-I)*aj r s (x j) (y j) * ((I*(2:CC)⁻¹)*(Y (update x j r) (update y j s) -
       Y (update x j s) (update y j r))))):=by
 ext x y;simp only[aA2,sA3,uA,fA,rS,qM,ak,al,aj,bA3,sG2];by_cases a:x j=y j
 · have E:∀ r:Fin (d j),∀ s∈uV.erase r, -I*(I*((if r=x j∧s=y j then (1:CC) else 0) +(if s=x j∧r=y j
    then 1 else 0))) *(2⁻¹*(Y (update x j r) (update y j s) +Y (update x j s) (update y j r))) +
    -I*((if r=x j∧s=y j then (1:CC) else 0) - (if s=x j∧r=y j then 1 else 0)) *(I*2⁻¹*(Y (update x j
    r) (update y j s) -
      Y (update x j s) (update y j r)))=0:=fun r s w=>by
    have z:s≠r:=nM w;have P : ¬(r=x j∧s=y j):=fun q=>z (q.2.trans (a.symm.trans q.1.symm))
    have U : ¬(s=x j∧r=y j):=(fun q=>z (q.1.trans (a.trans q.2.symm)));rw[iN P,iN U];ring
   rw[sZ fun r _=>sZ fun s w=>E r s w,xZ2,dZ]
   have F:∑ c:Fin (d j),Y (update x j c) (update y j c)=0:=by
    have:=cF (cF D x) y
    simp only[xH,iP a,zA2] at this;exact rL3 (yM this) (inv_ne_zero H)
   have C (c:Fin (d j)):-I*(I*((if c=x j∧c=y j then (1:CC) else 0) - (if e=x j∧e=y j then 1 else
    0))) *(2⁻¹*(Y (update x j c) (update y j c) +Y (update x j c) (update y j c))) =(if c=x j then Y
    x y else 0) - (if e=x j then 1 else 0)*Y (update x j c) (update y j c):=by
     have N:(c=x j∧c=y j)↔c=x j:=⟨fun q=>q.1,fun q=>⟨q,q.trans a⟩⟩
     have O:(e=x j∧e=y j)↔e=x j:=⟨fun q=>q.1,fun q=>⟨q,q.trans a⟩⟩
     simp only[N,O];have o : -I*I=1:=(by linear_combination -I_sq);by_cases h:c=x j
     · subst h;have i:update x j (x j)=x:=uQ j x;have l:update y j (x j)=y:=a▸uQ j y
       simp only[↓reduceIte,i,l];linear_combination ((1-if e=x j then (1:CC) else 0)*Y x y)*o
     · simp only[h,↓reduceIte]
       linear_combination (-(if e=x j then (1:CC) else 0) *Y (update x j c) (update y j c))*o
   simp_rw[C];rw[sF2,←fU,F,xZ2,bZ,sum_ite_eq',iP (mU _)]
 · have G(c:Fin (d j)):-I*(I*((if c=x j∧c=y j then (1:CC) else 0) - (if e=x j∧e=y j then 1 else 0)))
    *(2⁻¹*(Y (update x j c) (update y j c) +Y (update x j c) (update y j c)))=0:=by
    rw[iN (fun q:c=x j∧c=y j=>a (q.1.symm.trans q.2)),iN (fun q:e=x j∧e=y j=>a (q.1.symm.trans
     q.2))];ring
   rw[sZ fun c _=>G c,zR]
   have o : -I*I=1:=(by linear_combination -I_sq);have i:update x j (x j)=x:=uQ j x
   have l:update y j (y j)=y:=uQ j y
   have J(r:Fin (d j)):∑ s∈uV.erase r,(-I*(I*((if r=x j∧s=y j then (1:CC) else 0) +(if s=x j∧r=y j
    then 1 else 0))) *(2⁻¹*(Y (update x j r) (update y j s) +Y (update x j s) (update y j r)))
    +-I*((if r=x j∧s=y j then (1:CC) else 0) - (if s=x j∧r=y j then 1 else 0)) *(I*2⁻¹*(Y (update x
    j r) (update y j s) - Y (update x j s) (update y j r)))) =if r=x j then Y x y else if r=y j then
    Y x y else 0:=by
    by_cases u:r=x j
    · subst u;rw[iP rfl,sG (y j)]
      · rw[iP ⟨rfl,rfl⟩,iN (fun q:y j=x j∧_=>a q.1.symm),i,l]
        linear_combination -Y x y*I_sq
      · intro s _ M;rw[iN (fun q:_∧s=y j=>M q.2),iN (fun q:_∧x j=y j=>a q.2)];ring
      · intro h;exact fE (h (wE ⟨nY a,mU _⟩))
    · rw[iN u];by_cases v:r=y j
      · subst v;rw[iP rfl,sG (x j)]
        · rw[iN (fun q:y j=x j∧_=>a q.1.symm),iP ⟨rfl,rfl⟩,i,l]
          linear_combination -Y x y*I_sq
        · intro s _ K;rw[iN (fun q:y j=x j∧_=>a q.1.symm),iN (fun q:s=x j∧_=>K q.1)];ring
        · intro h;exact fE (h (wE ⟨a,mU _⟩))
      · rw[iN v];exact sZ fun s _=>by rw[iN (fun q:r=x j∧_=>u q.1),iN (fun q:_∧r=y j=>v q.2)];ring
   push_cast;trans (1/2:CC)*∑ r:Fin (d j),(if r=x j then Y x y else if r=y j then Y x y else 0)
   · symm;rw[←aQ _ _ (mU (x j)),iP rfl, ←aQ _ _ (wE ⟨nY a,mU (y j)⟩),iN (nY a),iP rfl,sZ fun r A=>by
       rw[iN (nM (oM A)),iN (nM A)]];ring
   · refine kA _ (sC rfl fun r _=>(J r).symm.trans (sC rfl fun s _=>by
       rfl))
private lemma a9 {p} {d : Fin p → ℕ} (j : Fin p) :
 xH j (0:MX (zA d) (zA d) CC)=0:=by
 ext x y;simp[xH]
private lemma ci {p} {d : Fin p → ℕ} (j : Fin p) (X Y : MX (zA d) (zA d) CC) :
 xH j (X+Y)=xH j X+xH j Y:=by
 ext x y;by_cases h:x j=y j <;> simp[xH,h,sD,mul_add]
private lemma bx {p} {d : Fin p → ℕ} (j : Fin p) (c : CC) (X : MX (zA d) (zA d) CC) :
 xH j (c•X)=c•xH j X:=by
 ext x y;by_cases h:x j=y j <;> simp[xH,h,←fU,mul_left_comm]
private lemma bL {p} {d : Fin p → ℕ} (hd : ∀ i, 1 ≤ d i)
 {L : SM RR (MX (zA d) (zA d) CC)}
 (f0 : ∀ X ∈ L, Xᴴ = -X)
 (aB : ∀ (j : Fin p), ∀ G ∈ aF d j, ∀ X ∈ L, G * X - X * G ∈ L)
 {S : FS (Fin p)} (hS : S ⊆ zH d)
 {X : MX (zA d) (zA d) CC} (ab : X ∈ iT d S) (bt : X ≠ 0)
 (ac : X ∈ L) :
 ∀{Y:MX (zA d) (zA d) CC},Y∈iT d S→Y∈L:=by
 have ad:∀{j:Fin p} {W:MX (zA d) (zA d) CC},xH j W=W →(∀ x y,x j≠y j→W x
  y=0) ∧(∀ x y a,W (update x j a) (update y j a) =if x j=y j then W x y else W (update x j a)
  (update y j a)) :=
  fun{j W} hW=>⟨fun x y cB=>by rw[←hW];simp[xH,cB],fun x y a=>by
    by_cases h:x j=y j
    · rw[iP h];conv_lhs=>rw[←hW]
      conv_rhs=>rw[←hW]
      simp[xH,h]
    · rw[iN h]⟩
 have b1:∀{j:Fin p} {W:MX (zA d) (zA d) CC},xH j W=W→∀ x y (a b:Fin (d
  j)),W (update x j a) (update y j a) =
   W (update x j b) (update y j b):=fun{j W} hW x y a b=>by
  conv_lhs=>rw[←hW]
  conv_rhs=>rw[←hW]
  simp[xH]
 induction S using Finset.induction_on generalizing L X with
 | empty =>
  intro Y hY
  have an:∀{W:MX (zA d) (zA d) CC},W∈iT d ∅ →∃ r:RR,W=r•(I•1):=fun{W} hW=>by
   let O:zA d:=fun i=>⟨0,hd i⟩
   have eA:(W O O).re=0:=by
    have:=kA Complex.re (cF (cF hW.1 O) O)
    simp at this;linarith
   refine⟨(W O O).im,?_⟩
   ext x y;by_cases D:x=y
   · subst D;have c3:∀ s:FS (Fin p),∀ u v:zA d,(∀ i∉s,u i=v i) → W u u=W v v:=fun s=>by
      refine Finset.induction_on s (fun u v h=>by rw[show u=v from funext fun i=>h i (by simp)]) ?_
      intro j s _ ih u v c2;have hw:=b1 (hW.2.2 j (by simp)) u u (u j) (v j);simp only[uQ] at hw
      exact hw.trans (ih _ v fun i hi=>by
       by_cases ep:i=j<;>[subst ep;simp[ep,c2 i (by simp[hi,ep])]];simp)
     rw[c3 univ x O (by simp)]
     apply kX2<;>simp[eA,real_smul]
   · obtain⟨j,hj⟩:=V1 D;rw[(ad (hW.2.2 j (by simp))).1 x y hj];simp[oN D]
  obtain⟨rx,eU⟩:=an ab;obtain⟨ry,f9⟩:=an hY;have c6:rx≠0:=fun h=>bt (by simp[eU,h])
  have:Y=(ry/rx)•X:=by rw[eU,f9,sS2,div_mul_cancel₀ _ c6]
  exact this▸L.smul_mem _ ac
 | @insert j S hj ih =>
  have f6:S⊆zH d:=(subset_insert j S).trans hS;have fL:2≤d j:=(F1 (hS (mH j S))).2
  let E:Fin (d j):=⟨0,by omega⟩
  let e:MX (Fin (d j)) (Fin (d j)) CC→MX (zA d) (zA d) CC →
   MX (zA d) (zA d) CC:=fun A W=>of fun x y =>
   (-I)*A (x j) (y j)*W (update x j E) (update y j E)
  let l:Fin (d j)→Fin (d j)→MX (zA d) (zA d) CC →
   MX (zA d) (zA d) CC:=fun a b Z x y =>
   if x j=y j then ((2:CC)⁻¹)*(Z (update x j a) (update y j b) +Z (update x j b) (update y j a))
   else 0
  let b2:Fin (d j)→Fin (d j)→MX (zA d) (zA d) CC →
   MX (zA d) (zA d) CC:=fun a b Z x y =>
   if x j=y j then (I*(2:CC)⁻¹)*(Z (update x j a) (update y j b) - Z (update x j b) (update y j a))
   else 0
  have aa:∀(a b:Fin (d j)) {Z},Z∈iT d (insert j S) →
   l a b Z∈iT d S∧b2 a b Z∈iT d S:=fun a b {Z} hZ=>by
   have o:=dj hd hj a b hZ (2:CC)⁻¹ 1 (by simp) (by norm_num)
   have C:=dj hd hj a b hZ (I*(2:CC)⁻¹) (-1) (by simp) (by norm_num)
   have F:l a b Z=of fun x y=>if x j=y j then (2:CC)⁻¹*(Z (update x j a) (update y j b) +
     1*Z (update x j b) (update y j a)) else 0:=by ext;simp[l]
   have H:b2 a b Z=of fun x y=>if x j=y j then (I*(2:CC)⁻¹)*(Z (update x j a) (update y j b) +
     (-1)*Z (update x j b) (update y j a)) else 0:=by
    ext;simp[b2,bE2]
   exact⟨F▸o,H▸C⟩
  have c7:∀(A:MX (Fin (d j)) (Fin (d j)) CC),Aᴴ = -A→A.trace=0 →∀{Z:MX (zA d) (zA d)
   CC},Z∈iT d (insert j S) → ag j A*Z-Z*ag j A∈iT d (insert j S) :=fun A hAc hAt {Z} hZ=>ch A hAc hZ
  have aA:∀{Z},Z∈L→∀{a b:Fin (d j)},a≠b → e (ak a b) (l a a Z-l b b Z)∈L:=fun{Z} hZL {a b} hab=>by
   have er:=eQ aB hZL hab;suffices heq:e (ak a b) (l a a Z-l b b Z)=_ from heq▸er
   ext x y;rw[fA]
   have fb:(l a a Z-l b b Z) (update x j E) (update y j E) =Z (update x j a) (update y j a) -
     Z (update x j b) (update y j b):=by
    change l a a Z _ _-l b b Z _ _=_;simp only[l,uS,uD,↓reduceIte];ring
   dsimp only[e,of_apply];rw[fb];simp only[ak,sA3,bA3,sG2,qM];by_cases o:x j=a∧y j=a
   · have C : ¬(b=x j∧b=y j):=fun q=>hab (o.1.symm.trans q.1.symm)
     have J:update x j a=x:=(by rw[←o.1,uQ]);have N:update y j a=y:=by rw[←o.2,uQ]
     rw[iP o,iP ⟨o.1.symm,o.2.symm⟩,iN C,J,N]
     linear_combination (Z (update x j b) (update y j b)-Z x y) *I_sq
   · rw[iN o,iN (fun q:a=x j∧a=y j=>o ⟨q.1.symm,q.2.symm⟩)]
     by_cases C:x j=b∧y j=b
     · have J:update x j b=x:=(by rw[←C.1,uQ]);have N:update y j b=y:=by rw[←C.2,uQ]
       rw[iP C,iP ⟨C.1.symm,C.2.symm⟩,J,N]
       linear_combination (Z (update x j a) (update y j a)-Z x y) *I_sq
     · rw[iN C,iN (fun q:b=x j∧b=y j=>C ⟨q.1.symm,q.2.symm⟩)];ring
  have c5:∃(a₀ P:Fin (d j)) (W0:MX (zA d) (zA d) CC),
   a₀≠P∧W0∈iT d S∧W0≠0∧e (ak a₀ P) W0∈L:=by
   have a1:∀{Z},Z∈L→Z∈iT d (insert j S) →∀{a b:Fin (d j)},a≠b → l a a Z-l b b Z≠0 →∃ a₀ P
    W0,a₀≠P∧W0∈iT d S∧W0≠0∧e (ak a₀ P) W0∈L :=fun{Z} hZL hZi {a b} hab cB =>
     ⟨a,b,l a a Z-l b b Z,hab,(xM d S).sub_mem (aa a a hZi).1 (aa b b hZi).1,cB,aA
      hZL hab⟩
   by_cases c0:∃ a b:Fin (d j),a≠b∧l a a X-l b b X≠0
   · obtain⟨a,b,hab,cB⟩:=c0;exact a1 ac ab hab cB
   · have c4:∀ x y,x j=y j→X x y=0:=fun x y D=>by
      have heq(a:Fin (d j)):X (update x j a) (update y j a)=X x y:=by
        by_cases ha:a=x j
        · subst ha;rw[uQ j x,show update y j (x j)=y from D▸uQ j y]
        · have h0:l a a X-l (x j) (x j) X=0 :=bK fun hn=>c0 ⟨a,x j,ha,hn⟩
          have hv:=cF (cF h0 x) y;change l a a X x y-l (x j) (x j) X x y=0 at hv;dsimp only[l] at hv
          have fr:update y j (x j)=y:=by rw[D];exact uQ j y
          rw[iP D,iP D,uQ j x,fr] at hv;linear_combination hv
      have f1:xH j X x y=0 :=cF (cF (ab.2.1 j (mH j S)) x) y
      have ek:(d j:CC)≠0:=Z2 (by omega);simp only[xH,iP D,heq,sK3,cU,kF,nU] at f1
      rwa [←aX,iV ek,oX] at f1
     have⟨x,y,hxy_ne⟩:∃ x y,X x y≠0:=by
      by_contra c2;exact bt (xE fun x y =>
       bK fun h=>c2 ⟨x,y,h⟩)
     have hab:x j≠y j:=(fun h=>hxy_ne (c4 x y h));set a:=x j;set b:=y j
     let ZS:=ag j (al a b)*X-X*ag j (al a b);let ZT:=ag j (aj a b)*X-X*ag j (aj a b)
     have dw:ZS∈L:=aB j _ ((aO j a b).2.1 hab) X ac;have eb:ZT∈L:=aB j _ ((aO j a b).2.2 hab) X ac
     have ea:ZS∈iT d (insert j S) :=ch (al a b) ((aL a b).2.1 hab).1 ab
     have ef:ZT∈iT d (insert j S) :=ch (aj a b) ((aL a b).2.2 hab).1 ab
     have be:l a a ZS-l b b ZS≠0∨l a a ZT-l b b ZT≠0:=by
      by_contra cA;obtain⟨o,C⟩:=not_or.mp cA;have J:update x j a=x:=uQ j x
      have N:update y j b=y:=uQ j y
      have d0:∀ Z:MX (zA d) (zA d) CC,l a a Z-l b b Z=0 →
       Z x (update y j a)-Z (update x j b) y=0:=fun Z hZ0=>by
       have ev:l a a Z x (update y j a) - l b b Z x (update y j a)=0 :=cF (cF hZ0 x) (update y j a)
       change l a a Z x (update y j a)-l b b Z x (update y j a)=0 at ev
       simp only[l,uS,uD,show x j=a from rfl,↓reduceIte,J,N] at ev;linear_combination ev
      have F:=d0 ZS (nN3 o);have H:=d0 ZT (nN3 C)
      have f2:2*I*(X (update x j b) (update y j a) - X x y)=0:=by
       dsimp only[ZS] at F
       simp only[dg j hab,uS,uD,show x j=a from rfl,show y j=b from rfl,hab,hab.symm,↓reduceIte,J,N]
        at F
       linear_combination F
      have f3:2*(X (update x j b) (update y j a)+X x y)=0:=by
       dsimp only[ZT] at H
       simp only[ce j hab,uS,uD,show x j=a from rfl,show y j=b from rfl,hab,hab.symm,↓reduceIte,J,N]
        at H
       linear_combination H
      apply hxy_ne
      have d3:X (update x j b) (update y j a)-X x y=0 :=rL3 (yM f2) (mN3 tZ iZ)
      linear_combination (1/4:CC)*f3-(1/2:CC)*d3
     rcases be with o|C
     · exact a1 dw ea hab o
     · exact a1 eb ef hab C
  obtain⟨a₀,P,W0,eg,c1,cj,dm⟩:=c5
  have a2:∀ A:MX (Fin (d j)) (Fin (d j)) CC,Aᴴ = -A→A.trace=0 →∀ W∈iT d S,e A W∈L:=by
   have ba G A W:ag j G*e A W-e A W*ag j G =e (G*A-A*G) W:=by
    ext x y;rw[aJ];simp only[e,fA,uD,uS,bA3,mP3,xB,fU,uF,←sF2];exact sC rfl fun k _=>by ring
   let K:SM RR (MX (Fin (d j)) (Fin (d j)) CC) :=
    {
     carrier:={A | e A W0∈L}
     zero_mem':=by
      have:e 0 W0=0:=by ext;simp[e]
      change e 0 W0∈L;rw[this];exact L.zero_mem
     add_mem':=fun{A B} hA hB=>by
      have:e (A+B) W0=e A W0+e B W0:=by ext x y;simp only[e,fA,aA2];ring
      change e (A+B) W0∈L;rw[this];exact L.add_mem hA hB
     smul_mem':=fun r {A} hA=>by
      have:e (r•A) W0=r•e A W0:=by ext x y;simp only[e,fA,sA3,rS];ring
      change e (r•A) W0∈L;rw[this];exact L.smul_mem r hA}
   intro A hAc hAt;have f5:A∈K:=eM (fun G hGc hGt B hBK=>by
     change e (G*B-B*G) W0∈L;rw[←ba];exact aB j _ ⟨G,hGc,hGt,rfl⟩ _ hBK)
    eg dm hAc hAt
   have bb:∀ k≠j,∀ G:MX (Fin (d k)) (Fin (d k)) CC,∀ W,ag k G*e A W-e A W*ag k G =
     e A (ag k G*W-W*ag k G):=fun k w G W=>by
    ext x y;rw[aJ];dsimp only[e,of_apply];rw[aJ];simp only[uN (nY w),fU,xB]
    refine sC rfl fun r _ => ?_
    have eB(z:zA d):update (update z j E) k r =update (update z k r) j E:=update_comm (nY w)
     E r z
    simp only[eB,uN w];ring
   let M:SM RR (MX (zA d) (zA d) CC) :=
    {
     carrier:={W | Wᴴ = -W∧xH j W=W∧e A W∈L}
     zero_mem':=⟨by simp,a9 j,by
      have:e A 0=0:=by ext;simp[e]
      rw[this];exact L.zero_mem⟩
     add_mem':=fun{U V} hU hV =>
      ⟨by rw[jA,hU.1,hV.1,gD],by exact(ci j U V).trans (congrArg₂ (· + ·) hU.2.1 hV.2.1),by
        have:e A (U+V)=e A U+e A V:=by ext x y;simp only[e,fA,aA2];ring
        change e A (U+V)∈L;rw[this];exact L.add_mem hU.2.2 hV.2.2⟩
     smul_mem':=fun r {U} hU =>
      ⟨by rw[jS,sV,hU.1,gS],by exact(bx j (r:CC) U).trans (kA ((r:CC) • ·) hU.2.1),by
        have:e A (r•U)=r•e A U:=by ext x y;simp only[e,fA,sA3,rS];ring
        change e A (r•U)∈L;rw[this];exact L.smul_mem r hU.2.2⟩}
   have cf:∀ k,∀ G∈aF d k,∀ W∈M,G*W-W*G∈M:=by
    rintro k _ ⟨G,hGc,hGt,rfl⟩ W hW;have d4:(ag k G)ᴴ = -ag k G:=by
     ext x y;simp only[cT,nA2,ag,zD];rw[←mQ _ _ (mU k), ←mQ _ _ (mU k),star_mul,rD,map_prod]
     simp only[↓reduceDIte];have o:(starRingEnd CC) (G (y k) (x k)) = -G (x k) (y k):=by
      simpa[conjTranspose_apply] using cF (cF hGc (x k)) (y k)
     rw[o,mul_neg,neg_inj,xC2];refine kA (G (x k) (y k) * ·) ?_
     exact pC rfl fun i hi=>by rw[dN (nM hi)];simp[mA2,eq_comm]
    have d1:∀(u v:zA d),u j≠v j→W u v=0:=fun u v hn=>by rw[←hW.2.1,xH,iN hn]
    have eC(G':MX (Fin (d j)) (Fin (d j)) CC):ag j G'*W-W*ag j G'=0:=xE fun x y=>by
     rw[aJ,zA2,sF2,sG (y j) (fun r _ hr=>by rw[d1 _ _ (by simpa using hr),xZ2]) (by simp),
      sG (x j) (fun r _ hr=>by rw[d1 _ _ (by simpa using hr.symm),zX]) (by simp)]
     have f7:=cF (cF hW.2.1 (update x j (y j))) y;have f8:=cF (cF hW.2.1 x) (update y j (x j))
     have f4:W (update x j (y j)) y=W x (update y j (x j)):=by
      rw[←f7,←f8];simp[xH,update_idem]
     rw[f4];ring
    refine⟨by simp[conjTranspose_mul,d4,hW.1,bE2],?_,?_⟩
    · by_cases w:k=j
      · subst w;rw[eC G,a9]
      · ext x y;by_cases D:x j=y j
        · simp only[xH,iP D];rw[aJ];simp only[aJ]
          have eB(z:zA d) a r:update (update z j a) k r=update (update z k r) j
           a:=update_comm (nY w) a r z
          simp only[eB];rw[sC3,fU];refine sC rfl fun r _ => ?_
          have fj:update x k r j=y j:=by rwa [uN (nY w)]
          have fz:x j=update y k r j:=(by rwa [uN (nY w)]);have F:=cF (cF hW.2.1 (update x k r)) y
          have H:=cF (cF hW.2.1 x) (update y k r);simp only[xH,iP fj,iP fz] at F H
          simp only[←F,←H,sF2,xB,fU,uF];exact congrArg₂ (· - ·) (sC rfl fun a _=>by
           simp only[uN w];ring)
           (sC rfl fun a _=>by
            simp only[uN w];ring)
        · simp only[xH,iN D];symm;rw[aJ];exact sZ fun r _=>by
           rw[d1 _ _ (by rwa [uN (nY w)]),d1 _ _ (by rwa [uN (nY w)]),xZ2,zX,bS2]
    · by_cases w:k=j
      · subst w;rw[eC G];have:e A 0=0:=by ext;simp[e]
        rw[this];exact L.zero_mem
      · rw[←bb k w];exact aB k _ ⟨G,hGc,hGt,rfl⟩ _ hW.2.2
   intro W hWi;exact(ih (L:=M) (fun _ h=>h.1) cf f6 c1 cj ⟨c1.1,c1.2.2 j hj,f5⟩ hWi).2.2
  intro Y hYi;have cm:Y=(∑ c:Fin (d j),e (ak c E) (l c c Y)) +(1/2:RR)•∑ r:Fin (d j),∑ s∈uV.erase r,
    (e (al r s) (l r s Y)+e (aj r s) (b2 r s Y)):=by
   have ek:(d j:CC)≠0:=Z2 (by have:=hd j;omega)
   refine(eR j E (hYi.2.1 j (mH j S)) ek).trans ?_
   ext x y;dsimp only[e,l,b2];simp only[aA2,sA3,uA,fA,rS];norm_num
  rw[cm];refine L.add_mem (L.sum_mem fun c _ => ?_) (L.smul_mem _ (L.sum_mem fun r _ =>
   L.sum_mem fun s hs => ?_))
  · exact a2 (ak c E) (aL c E).1.1 (aL c E).1.2 _ (aa c c hYi).1
  · obtain⟨hS,hT⟩:=(aL r s).2;have d2:r≠s:=(nM hs).symm
    exact L.add_mem (a2 (al r s) (hS d2).1 (hS d2).2 _ (aa r s hYi).1)
     (a2 (aj r s) (hT d2).1 (hT d2).2 _ (aa r s hYi).2)
private def aY {p : ℕ} (d : Fin p → ℕ) (S T : FS (Fin p)) : FS (FS (Fin p)) := (S∪T).powerset.filter
 fun R => symmDiff S T⊆R ∧ (((R∩(S∩T))∩zK d).Nonempty∨Odd (R∩(S∩T)).card)
/-- Admissible Pauli supports of `mp`. -/
def markedPartitionFamily {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Finset (Finset (Fin p)) :=
  (activeFactors d).powerset.filter fun S =>
    S = ∅ ∨ ∃ B ∈ mp.blocks, S ⊆ B ∧ (B ∈ mp.bilBlocks → Odd S.card)
open Mathoverflow158540 renaming markedPartitionFamily -> xN
private def ck {p : ℕ} (d : Fin p → ℕ) (F : FS (FS (Fin p))) :Prop := F⊆(zH d).powerset ∧
 ∅∈F ∧ (∀ j∈zH d,({j} : FS (Fin p))∈F) ∧ (∀ S∈F,∀ T∈F,aY d S T⊆F)
private lemma bj {p} {d : Fin p → ℕ} {S T R : FS (Fin p)} : R∈aY d S T ↔ R⊆S∪T∧symmDiff S T⊆R ∧
   (((R∩(S∩T))∩zK d).Nonempty∨Odd (R∩(S∩T)).card):=by
 simp[aY]
private lemma bk {p} {d : Fin p → ℕ} {S T : FS (Fin p)} {j : Fin p} (c : j ∈ S ∩ T) :
 symmDiff S T∪{j}∈aY d S T:=by
 obtain⟨a,e⟩:=K1 c;rw[bj]
 refine⟨union_subset Finset.symmDiff_subset_union (sU3 (uL2 T a)),Finset.subset_union_left,oR ?_⟩
 rw[show (symmDiff S T∪{j})∩(S∩T)={j} from fE2 fun x=>by
  simp only[mem_inter,mW,mY,mS]
  by_cases x=j<;>subst_vars<;>tauto,cS]
 exact odd_one
private lemma dk {p} {d : Fin p → ℕ} {S R : FS (Fin p)} (a : R ⊆ S) (c : Odd #R) :R∈aY d S S:=by
 rw[bj];simp[inter_eq_left.mpr a,a,c]
private lemma eS {p} {d : Fin p → ℕ} {S R : FS (Fin p)}
 {j : Fin p} (a : R ⊆ S) (c : j ∈ R) (e : j ∈ zK d) :
 R∈aY d S S:=by
 rw[bj];exact⟨by simpa using a,by simp,oL ⟨j,by simp[inter_eq_left.mpr a,c,e]⟩⟩
private lemma bc {e : Type*} [DE e] {a b c : e}
 (h : a ≠ b) (i : a ≠ c) (l : b ≠ c) :({a,b,c} : FS e).card=3:=by
 rw[cN (by simp[h,i]),cN (by simp[l]),cS]
private lemma dl {p} {d : Fin p → ℕ} (mp : zN d) : ck d (xN mp):=by
 refine⟨fB _ _,by simp[xN],fun j D => ?_,fun S hS T hT R hR => ?_⟩
 · obtain⟨B,M,N⟩:=yB (mp.2.2.2▸D);exact F2 ⟨wP (sU3 D),oR ⟨B,M,sU3 N,fun _=>odd_one⟩⟩
 · rw[bj] at hR;rcases(F1 hS).2 with rfl|⟨B1,u,w,G⟩;· simp at hR
   rcases(F1 hT).2 with rfl|⟨B2,K,y,H⟩;· simp at hR
   obtain⟨k,e⟩:(S∩T).Nonempty:=by
    rcases hR.2.2 with ⟨k,e⟩|⟨m,hm⟩
    · exact⟨k,(K1 (K1 e).1).2⟩
    · exact yC2 (lL (show 0<(R∩(S∩T)).card by omega)
       (cK2 inter_subset_right))
   have J:B1=B2:=bK fun O =>D1 (mp.2.2.1 u K O) (w (K1 e).1) (y (K1 e).2)
   subst J;have v:R⊆B1:=hR.1.trans (union_subset w y);refine F2 ⟨wP fun x o =>
    mp.2.2.2▸wB ⟨B1,u,v o⟩,
    oR ⟨B1,u,v,fun r => ?_⟩⟩
   obtain⟨c,hc⟩:Odd (R∩(S∩T)).card:=hR.2.2.resolve_left fun⟨q,E⟩=>by
    have:=(mp.5 B1 r).2 q (v (K1 (K1 E).1).1)
    have:=(F1 (K1 E).2).2;omega
   have F:R=symmDiff S T∪(R∩(S∩T)):=fE2 fun x=>by
    simp only[mW,mem_inter];refine⟨fun o => ?_,fun h=>h.elim (fun h=>hR.2.1 h) fun h=>h.1⟩
    by_cases i:x∈S<;>by_cases l:x∈T
    · exact oR ⟨o,i,l⟩
    · exact oL (mY.mpr (oL ⟨i,l⟩))
    · exact oL (mY.mpr (oR ⟨l,i⟩))
    · exact(mW.mp (hR.1 o)).elim (fun h=>(i h).elim) fun h=>(l h).elim
   have P : #R=#(symmDiff S T)+(R∩(S∩T)).card:=by
    conv_lhs=>rw[F]
    exact cJ3 (D2 fun x z A =>
     let C:=(K1 A).2
     (mY.mp z).elim (fun h=>h.2 (K1 C).2) fun h=>h.2 (K1 C).1)
   have z:=Finset.card_sdiff_add_card_inter S T
   have A : #(T\S) + #(S∩T)=#T:=by rw[Finset.inter_comm];exact Finset.card_sdiff_add_card_inter T S
   have h3 : #(symmDiff S T)=#(S\T) + #(T\S) :=cJ3 disjoint_sdiff_sdiff
   obtain⟨a,ha⟩:=G r;obtain⟨b,hb⟩:=H r;exact⟨a+b+c+1 - #(S∩T),by omega⟩
private lemma eT {e : Type*} [DE e] {c a b u v : e} (C : c ≠ a) (D : c ≠ b) (E : c ≠ u) (F : c ≠ v)
 (h : a ≠ u) (i : a ≠ v) (l : b ≠ u) (o : b ≠ v) :
 symmDiff ({c,a,b} : FS e) {c,u,v}∪{c}={c,a,b,u,v}:=by
 ext q;simp only[mW,mY,mN,mS];by_cases y:q=c;· simp[y]
 by_cases r:q=a;· subst r;simp[C.symm,h,i]
 by_cases w:q=b;· subst w;simp[D.symm,l,o]
 by_cases z:q=u;· subst z;simp[E.symm,h.symm,l.symm]
 by_cases A:q=v;· subst A;simp[F.symm,i.symm,o.symm]
 simp[y,r,w,z,A]
private lemma eW {p : ℕ} {F : FS (FS (Fin p))}
 (ab : ∀ {A B : FS (Fin p)}, A ∈ F → B ∈ F → ∀ j ∈ A, j ∈ B → symmDiff A B ∪ {j} ∈ F)
 (a2 : ∀ {S : FS (Fin p)} {x y z : Fin p}, S ∈ F → x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
  ({x, y, z} : FS (Fin p)) ∈ F)
 (h4 : ∀ {a b c v : Fin p}, a ≠ b → a ≠ c → a ≠ v → b ≠ c → b ≠ v → c ≠ v → ({a, b, c} : FS (Fin p))
  ∈ F → ({b, c, v} : FS (Fin p)) ∈ F → ∀ x ∈ ({a, b, c, v} : FS (Fin p)), ∀ y ∈ ({a, b, c, v} : FS
  (Fin p)), ∀ z ∈ ({a, b, c, v} : FS (Fin p)), x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : FS (Fin p)) ∈ F)
 {c a b u v : Fin p} (e : c ≠ a) (i : c ≠ b) (l : a ≠ b)
 (J : c ≠ u) (q : c ≠ v) (G : u ≠ v)
 (r : ({c, a, b} : FS (Fin p)) ∈ F) (C : ({c, u, v} : FS (Fin p)) ∈ F)
 (x : Fin p) (hx : x ∈ ({c, a, b, u, v} : FS (Fin p)))
 (y : Fin p) (hy : y ∈ ({c, a, b, u, v} : FS (Fin p)))
 (z : Fin p) (hz : z ∈ ({c, a, b, u, v} : FS (Fin p)))
 (M : x ≠ y) (N : x ≠ z) (O : y ≠ z) :
 ({x,y,z} : FS (Fin p))∈F:=by
 have E:∀{c a b v:Fin p},c≠a → c≠b → a≠b → c≠v→b≠v →({c,a,b} : FS (Fin p))∈F→({c,b,v} : FS (Fin
  p))∈F →(x=c∨x=a∨x=b∨x=v)→(y=c∨y=a∨y=b∨y=v) →(z=c∨z=a∨z=b∨z=v)→({x,y,z} : FS (Fin p))∈F :=
  fun{c a b v} e i l q hbv g1 g2 px py pz=>by
   have e1:({c,a,b} : FS (Fin p))={a,b,c} :=(iM2 c a {b}).trans (kA (insert a) (pair_comm c b))
   have e2:({c,b,v} : FS (Fin p))={b,c,v}:=iM2 c b {v};by_cases o:a=v
   · subst o;have X:∀{w:Fin p},w=c∨w=a∨w=b∨w=a → w∈({a,b,c} : FS (Fin p)):=fun h=>by
      rcases h with rfl|rfl|rfl|rfl
      · exact mJ2 (mJ2 (mG _))
      · exact mH _ _
      · exact mJ2 (mH _ _)
      · exact mH _ _
     have a1:({x,y,z} : FS (Fin p))⊆{a,b,c}:=fun w D=>by
      rcases N1 D with rfl|D;· exact X px
      rcases N1 D with rfl|D;· exact X py
      exact(S1 D)▸X pz
     have K:=qS2 a1 (by rw[bc M N O,bc l e.symm i.symm]);rw[K,←e1];exact g1
   · have Y:∀{w:Fin p},w=c∨w=a∨w=b∨w=v → w∈({a,b,c,v} : FS (Fin p)):=fun h=>by
      rcases h with rfl|rfl|rfl|rfl
      · exact mJ2 (mJ2 (mH _ _))
      · exact mH _ _
      · exact mJ2 (mH _ _)
      · exact mJ2 (mJ2 (mJ2 (mG _)))
     exact h4 l e.symm o i.symm hbv q (e1▸g1) (e2▸g2) x (Y px) y (Y py) z (Y pz) M N O
 have H{c a b:Fin p}:({c,a,b} : FS (Fin p))={c,b,a}:=kA (insert c) (pair_comm a b)
 have px:x=c∨x=a∨x=b∨x=u∨x=v:=by simpa only[mN,mS] using hx
 have py:y=c∨y=a∨y=b∨y=u∨y=v:=by simpa only[mN,mS] using hy
 have pz:z=c∨z=a∨z=b∨z=u∨z=v:=by simpa only[mN,mS] using hz
 have P:∀{w c a b v:Fin p},w=c∨w=a∨w=b∨w=b∨w=v → w=c∨w=a∨w=b∨w=v:=by
  rintro _ _ _ _ _ (h|h|h|h|h);exacts[oL h,oR (oL h),oR (oR (oL h)),oR (oR (oL h)),oR (oR (oR h))]
 have U:∀{w c a b u:Fin p},w=c∨w=a∨w=b∨w=u∨w=b → w=c∨w=a∨w=b∨w=u:=by
  rintro _ _ _ _ _ (h|h|h|h|h);exacts[oL h,oR (oL h),oR (oR (oL h)),oR (oR (oR h)),oR (oR (oL h))]
 have V:∀{w c a b v:Fin p},w=c∨w=a∨w=b∨w=a∨w=v → w=c∨w=b∨w=a∨w=v:=by
  rintro _ _ _ _ _ (h|h|h|h|h);exacts[oL h,oR (oR (oL h)),oR (oL h),oR (oR (oL h)),oR (oR (oR h))]
 have W:∀{w c a b u:Fin p},w=c∨w=a∨w=b∨w=u∨w=a → w=c∨w=b∨w=a∨w=u:=by
  rintro _ _ _ _ _ (h|h|h|h|h);exacts[oL h,oR (oR (oL h)),oR (oL h),oR (oR (oR h)),oR (oR (oL h))]
 by_cases aa:b=u
 · subst aa;exact E e i l q G r C (P px) (P py) (P pz)
 by_cases hbv:b=v
 · subst hbv;exact E e i l J G.symm r (H▸C) (U px) (U py) (U pz)
 by_cases Z:a=u
 · subst Z;exact E i e l.symm q G (H▸r) C (V px) (V py) (V pz)
 by_cases o:a=v
 · subst o;exact E i e l.symm J G.symm (H▸r) (H▸C) (W px) (W py) (W pz)
 have h5:symmDiff ({c,a,b} : FS (Fin p)) {c,u,v}∪{c}∈F :=ab r C c (mH c _) (mH c _)
 have K:=eT e i J q Z o aa hbv;exact a2 (K▸h5) hx hy hz M N O
private lemma eY {p} {d : Fin p → ℕ} {i mp : zN d}
 (w : xN i = xN mp) :i=mp:=by
 have l(m:zN d) {S}:S∈xN m ↔S=∅∨∃ B∈m.blocks,S⊆B∧(B∈m.bilBlocks→Odd
  #S):=
  ⟨fun h=>(F1 h).2,fun h=>F2 ⟨wP (by
    rcases h with rfl|⟨B,a,U,_⟩
    · exact qB _
    · exact fun x c=>m.isPartition.2.2▸wB ⟨B,a,U c⟩),h⟩⟩
 have K:∀(m:zN d) {x y B},B∈m.blocks→x∈B →(y∈B↔∃ S∈xN
  m,x∈S∧y∈S):=fun m {x y B} a c =>
  ⟨fun hy=>by
   by_cases F:x=y
   · exact⟨{x},(l m).mpr (oR ⟨B,a,sU3 c,fun _=>odd_one⟩),by simp,by simp[F]⟩
   by_cases r:B∈m.bilBlocks
   · obtain⟨z,aa,N⟩:=xM2 (s:={x,y}) (t:=B) (by rw[cR F];exact(m.bil_valid B r).1)
     have a1:z≠x:=(fun e=>N (e▸mH x {y}));have a2:z≠y:=fun e=>N (by rw[e];exact mJ2 (mG y))
     exact⟨{x,y,z},(l m).mpr (oR ⟨B,a,fun q v=>by
      simp only[mN,mS] at v
      rcases v with rfl|rfl|rfl<;>assumption,
      fun _=>⟨1,bc F a1.symm a2.symm⟩⟩),by simp,by simp⟩
   · exact⟨{x,y},(l m).mpr (oR ⟨B,a,fun q v=>by
      rcases N1 v with rfl|h
      · exact c
      · exact S1 h▸hy,fun h=>xJ h r⟩),by simp,by simp⟩,
   fun⟨S,V,M,Z⟩=>by
    rcases(l m).mp V with rfl|⟨B',A,H,_⟩;· simp at M
    exact(show B'=B from bK fun E =>
     D1 (m.isPartition.2.1 A a E) (H M) c)▸H Z⟩
 have G:∀(o u:zN d),xN o=xN u → o.blocks⊆u.blocks
  :=
  fun o u hf B a=>by
   obtain⟨x,c⟩:=o.isPartition.1 B a
   obtain⟨C,O,Y⟩:=yB (u.isPartition.2.2 ▸o.isPartition.2.2▸wB ⟨B,a,c⟩)
   have he:B=C:=fE2 fun y=>by rw[K o a c,hf,←K u O Y]
   exact he.symm▸O
 have D:i.blocks=mp.1 :=sA2 (G i mp w) (G mp i w.symm)
 have J:∀(m:zN d) {B},B∈m.blocks →(B∈m.bilBlocks↔3≤#B∧∀
  T⊆B,#T=2→T∉xN m) :=
  fun m {B} a=>⟨fun r=>⟨(m.bil_valid B r).1,fun T hTB hTc hTm=>by
   rcases(l m).mp hTm with rfl|⟨B',A,P,ho⟩;· simp at hTc
   obtain⟨x,c⟩:=yC2 (by omega:0<#T)
   have:B'=B:=bK fun E =>D1 (m.isPartition.2.1 A a E) (P c) (hTB c)
   obtain⟨k,hk⟩:=ho (this▸r);omega⟩,
   fun⟨h3,X⟩=>bK fun W=>by
    obtain⟨T,hTB,hTc⟩:=eS2 (s:=B) (n:=2) (by omega)
    exact X T hTB hTc ((l m).mpr (oR ⟨B,a,hTB,fun h=>xJ h W⟩))⟩
 refine mX2 D (fE2 fun B => ?_)
 by_cases a:B∈mp.1
 · rw[J i (D▸a),J mp a,w]
 · exact⟨fun h=>fE (a (D▸i.bil_subset h)),fun h=>fE (a (mp.4 h))⟩
private lemma eZ {p} {d : Fin p → ℕ} {F P L : FS (FS (Fin p))}
 (G : F ⊆ (zH d).powerset) (u : ∅ ∈ F)
 (V : ∀ j ∈ zH d, ({j} : FS (Fin p)) ∈ F)
 (w : zL (zH d) P)
 (H : L ⊆ P) (z : ∀ B ∈ L, 3 ≤ #B ∧ ∀ i ∈ B, d i = 2)
 (y : ∀ B ∈ L, ∀ S ∈ F, S ⊆ B → S.Nonempty → Odd #S)
 (C : ∀ B ∈ P, B ∉ L → 2 ≤ #B → ∃ E ∈ F, E ⊆ B ∧ E.Nonempty ∧ Even #E)
 (A : ∀ S ∈ F, S.Nonempty → ∃ B ∈ P, S ⊆ B)
 (D : ∀ B ∈ L, ∀ S, S ⊆ B → Odd #S → S ∈ F)
 (J : ∀ {B E : FS (Fin p)}, B ∈ P → E ∈ F → E ⊆ B → E.Nonempty → Even #E → ∀ S, S ⊆ B → S.Nonempty →
  S ∈ F) :
 F=xN ⟨P,w,L,H,z⟩:=fE2 fun S=>by
 simp only[xN,mF,mP];refine⟨fun o=>⟨yP2 (G o),?_⟩,fun⟨_,h⟩ => ?_⟩
 · rcases S.eq_empty_or_nonempty with rfl|v;· exact oL rfl
   obtain⟨B,e,a⟩:=A S o v;exact oR ⟨B,e,a,fun c=>y B c S o a v⟩
 · rcases h with rfl|⟨B,e,a,W⟩;· exact u
   rcases S.eq_empty_or_nonempty with rfl|⟨r,l⟩;· exact u
   by_cases c:B∈L;· exact D B c S a (W c)
   by_cases K : #B≤1
   · exact(Finset.eq_singleton_iff_unique_mem.mpr ⟨l,fun q X=>Finset.card_le_one.mp K q (a X) r (a
      l)⟩) ▸V r
      (w.2.2▸wB ⟨B,e,a l⟩)
   · obtain⟨E,N,M,U,O⟩:=C B e c (by omega);exact J e N M U O S a ⟨r,l⟩
private lemma e3 {p : ℕ} {F : FS (FS (Fin p))} {B : FS (Fin p)}
 (E : ∀ r ∈ B, ({r} : FS (Fin p)) ∈ F)
 (o : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : FS (Fin p)) ∈ F)
 (H : ∀ {A C : FS (Fin p)} {j : Fin p}, A ∈ F → C ∈ F → j ∈ A → j ∈ C → symmDiff A C ∪ {j} ∈ F)
 (R : FS (Fin p)) (a : R ⊆ B) (D : Odd #R) :R∈F:=by
 obtain⟨k,hk⟩:=D
 induction k generalizing R with
 | zero =>
  obtain⟨r,rfl⟩:=yO3 (by omega : #R=1);exact E r (a (mG r))
 | succ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl|_
  · obtain⟨x,y,z,J,K,N,rfl⟩:=Finset.card_eq_three.mp (by omega : #R=3)
    exact o x (a (by simp)) y (a (by simp)) z (a (by simp)) J K N
  · obtain⟨x,c⟩:=yC2 (by omega:0<#R);obtain⟨y,i⟩:=yC2 (show 0<#(R.erase x) by rw[cD c];omega)
    set R':=(R.erase x).erase y;have G : #R'=2*k+1:=by simp only[R',cD i,cD c];omega
    obtain⟨z,e⟩:=yC2 (by omega:0<#R');have M:=nM i;have u:=oM i;have P:=nM e;have O:=nM (oM e)
    have v:=oM (oM e);have U:=ih R' (fun q W=>a (oM (oM W))) G
    have V:=o z (a v) x (a c) y (a u) O P M.symm
    refine(show symmDiff R' {z,x,y}∪{z}=R from fE2 fun q => ?_) ▸H U V e (mH z _)
    simp only[R',mW,mY,mem_erase,mN,mS];by_cases h:q=z;· subst h;simp[v]
    by_cases l:q=x;· subst l;simp[c,h]
    by_cases w:q=y;· subst w;simp[u,h,l]
    simp[h,l,w]
private lemma e4 {p : ℕ} {F : FS (FS (Fin p))}
 (U : ∀ {S T : FS (Fin p)} {j : Fin p}, S ∈ F → T ∈ F → j ∈ S → j ∈ T → symmDiff S T ∪ {j} ∈ F)
 {a b c v : Fin p} (l : a ≠ b) (o : a ≠ c) (H : a ≠ v)
 (J : b ≠ c) (A : b ≠ v) (C : c ≠ v)
 (E : ({a, b, c} : FS (Fin p)) ∈ F) (G : ({b, c, v} : FS (Fin p)) ∈ F)
 {x y z : Fin p} (hx : x ∈ ({a, b, c, v} : FS (Fin p)))
 (hy : y ∈ ({a, b, c, v} : FS (Fin p))) (hz : z ∈ ({a, b, c, v} : FS (Fin p)))
 (K : x ≠ y) (M : x ≠ z) (N : y ≠ z) :
 ({x,y,z} : FS (Fin p))∈F:=by
 have O {q r:Fin p} (n1:({a,q,r} : FS (Fin p))∈F) (n2:({q,r,v} : FS (Fin p))∈F) (haq:a≠q) (har:a≠r)
  (hqv:q≠v) (hrv:r≠v):({a,q,v} : FS (Fin p))∈F:=by
  have h:=U (j:=q) n1 n2 (by simp) (by simp)
  rwa [show symmDiff ({a,q,r} : FS (Fin p)) {q,r,v}∪{q}={a,q,v} by
   ext u;simp only[mW,mY,mN,mS];constructor
   · rintro((⟨rfl|rfl|rfl,g⟩ | ⟨rfl|rfl|rfl,g⟩) | rfl)<;>tauto
   · rintro(rfl|rfl|rfl);exacts[oL (oL ⟨oL rfl,by
      tauto⟩),oR rfl,oL (oR ⟨oR (oR rfl),by tauto⟩)]] at h
 have Y:=O E G l o A C;have Z:=O (by simpa[pair_comm] using E) (by simpa[iM2] using G) o l C A
 have P:({x,y,z} : FS (Fin p))⊆{a,b,c,v}:=fun u i=>by
  simp only[mN,mS] at i
  rcases i with rfl|rfl|rfl<;>assumption
 have D {w r s t:Fin p} (hw:w∉({x,y,z} : FS (Fin p))) (hrs:r≠s) (hrt:r≠t) (hst:s≠t)
  (hcover:∀ u∈({a,b,c,v} : FS (Fin p)),u=w∨u∈({r,s,t} : FS (Fin p))) :
  ({x,y,z} : FS (Fin p))={r,s,t} :=
  qS2 (fun u i =>
   (hcover u (P i)).resolve_left fun e=>hw (e▸i))
   (by rw[bc hrs hrt hst,bc K M N])
 by_cases V:a∈({x,y,z} : FS (Fin p))
 · by_cases W:b∈({x,y,z} : FS (Fin p))
   · by_cases X:c∈({x,y,z} : FS (Fin p))
     · exact(qS2 (show ({a,b,c} : FS (Fin p))⊆{x,y,z} from fun u i=>by
         simp only[mN,mS] at i
         rcases i with rfl|rfl|rfl<;>assumption)
        (by rw[bc K M N,bc l o J]))▸E
     · exact D X l H A (fun u i=>by simp only[mN,mS] at i;rcases i with rfl|rfl|rfl|rfl<;>simp)▸Y
   · exact D W o H C (fun u i=>by simp only[mN,mS] at i;rcases i with rfl|rfl|rfl|rfl<;>simp)▸Z
 · exact D V J A C (fun u i=>by simp only[mN,mS] at i;rcases i with rfl|rfl|rfl|rfl<;>simp)▸G
private theorem cl {p : ℕ} (d : Fin p → ℕ) {F : FS (FS (Fin p))} (hF : ck d F) :
 ∃! mp:zN d,F=xN mp:=by
 obtain⟨aB,f4,cA,b0⟩:=hF
 have N:∀{S T:FS (Fin p)} {j:Fin p},S∈F→T∈F→j∈S→j∈T → symmDiff S T∪{j}∈F:=fun l hT W e0 =>
  b0 _ l _ hT (bk (K2 ⟨W,e0⟩))
 have b1:∀{S:FS (Fin p)} {a b c:Fin p},S∈F → a∈S→b∈S → c∈S → a≠b → a≠c→b≠c→({a,b,c} : FS (Fin p))∈F
  :=fun l ha hb hc G f5 d4=>b0 _ l _ l (dk (by
    intro u C;simp only[mN,mS] at C
    rcases C with rfl|rfl|rfl<;>assumption)
   ⟨1,bc G f5 d4⟩)
 let cj (i j:Fin p):Prop:=∃ S∈F,i∈S∧j∈S
 have ab:∀ i∈zH d,cj i i:=fun i o=>⟨{i},cA i o,by simp,by simp⟩
 have a1:∀{i j k},cj i j → cj j k → cj i k:=by
  rintro i j k ⟨S,l,U,W⟩ ⟨T,hT,e0,c3⟩;by_cases ek:i∈T;· exact⟨T,hT,ek,c3⟩
  by_cases d0:k∈S;· exact⟨S,l,U,d0⟩
  exact⟨_,N l hT W e0,uL2 _ (mY.mpr (oL ⟨U,ek⟩)),uL2 _ (mY.mpr (oR ⟨c3,d0⟩))⟩
 let M (i:Fin p):FS (Fin p):=(zH d).filter (cj i)
 have ac:∀{i j},i∈zH d→j∈M i→M i=M j:=fun o hj=>by
  obtain⟨_,S,l,U,W⟩:=F1 hj;exact fE2 fun k=>by
   simp only[M,mF];exact⟨fun⟨hk,h⟩=>⟨hk,a1 ⟨S,l,W,U⟩ h⟩,fun⟨hk,h⟩=>⟨hk,a1 ⟨S,l,U,W⟩ h⟩⟩
 let P:FS (FS (Fin p)):=(zH d).image M
 have Z:zL (zH d) P :=⟨fun B hB=>by
   obtain⟨i,o,rfl⟩:=I1 hB;exact⟨i,F2 ⟨o,ab i o⟩⟩,
   fun B1 h1q B2 h2q hne=>D2 fun k fT fW=>by
    obtain⟨i1,fz,rfl⟩:=I1 h1q;obtain⟨i2,fL,rfl⟩:=I1 h2q
    exact hne ((ac fz fT).trans (ac fL fW).symm),
   fE2 fun i=>by
    simp only[P,mB,mI,id_eq]
    exact⟨fun⟨_,⟨_,_,rfl⟩,o⟩=>(F1 o).1,fun o=>⟨M i,⟨i,o,rfl⟩,F2 ⟨o,ab i o⟩⟩⟩⟩
 have aA:∀ S∈F,S.Nonempty→∃ B∈P,S⊆B:=fun S l ⟨i,o⟩ =>
  ⟨M i,iG M (yP2 (aB l) o),fun j hj =>
   F2 ⟨yP2 (aB l) hj,S,l,o,hj⟩⟩
 have ad:∀{B},B∈P→∀ x∈B,∀ y∈B,∃ S∈F,S⊆B∧x∈S∧y∈S:=by
  intro B hBP x hx y hy;obtain⟨i0,fr,rfl⟩:=I1 hBP;obtain⟨_,S,l,X,Y⟩:=F1 ((ac fr hx)▸hy)
  obtain⟨B',f0,bt⟩:=aA S l ⟨x,X⟩
  have:B'=M i0:=bK fun hne =>D1 (Z.2.1 f0 hBP hne) (bt X) hx
  exact⟨S,l,this▸bt,X,Y⟩
 have d2:∀{a b c:Fin p},a≠b → a≠c→b≠c →({a,b} : FS (Fin p))∈F→({a,b,c} : FS (Fin p))∈F →({a,c} : FS
  (Fin p))∈F:=fun{a b c} _ _ d4 h1 h2 =>
  (show symmDiff ({a,b} : FS (Fin p)) {a,b,c}∪{a}={a,c} from fE2 fun u=>by
   by_cases A:u=a;· simp[A]
   by_cases O:u=b<;>simp[mY,A,O,d4]) ▸
   N h1 h2 (by simp) (by simp)
 have aa:∀{B},B∈P→∀{a b},a∈B→b∈B → a≠b →({a,b} : FS (Fin p))∈F→∀ R⊆B,R.Nonempty→R∈F:=by
  intro B hBP a b haB hbB G habF;have d1:∀ y∈B,y≠a→({a,y} : FS (Fin p))∈F:=fun y hy K=>by
   by_cases cf:y=b;· exact cf▸habF
   obtain⟨S,H,_,eg,Y⟩:=ad hBP a haB y hy;by_cases h2 : #S≤2
   · exact(qS2 (s:={a,y}) (fun u C=>by
      rcases N1 C with rfl|h
      · exact eg
      · exact S1 h▸Y) (by rwa [cR K.symm]))▸H
   · obtain⟨z,gf,gh⟩:=xM2 (s:={a,y}) (t:=S) (by rw[cR K.symm];omega)
     obtain⟨gg,gj⟩:z≠a∧z≠y:=by simpa using gh
     have c1:=b1 H eg gf Y gg.symm K.symm gj;by_cases eC:z=b
     · exact d2 G K.symm (nY cf) habF (eC▸c1)
     · have h4:({a,b,z,y} : FS (Fin p))∈F :=
        (show symmDiff ({a,b} : FS (Fin p)) {a,z,y}∪{a}={a,b,z,y} from fE2 fun u=>by
          by_cases A:u=a;· simp[A]
          by_cases O:u=b;· subst O;simp[mY,A,nY eC,nY cf]
          simp[mY,A,O]) ▸
         N habF c1 (by simp) (by simp)
       exact d2 G K.symm (nY cf) habF (b1 h4 (by simp) (by simp) (by simp) G K.symm (nY cf))
  have c4:∀ x∈B,∀ y∈B,x≠y→({x,y} : FS (Fin p))∈F:=fun x hx y hy J=>by
   by_cases c7:x=a;· exact c7▸d1 y hy (c7▸J).symm
   by_cases K:y=a;· exact K▸pair_comm a x▸d1 x hx c7
   have h1:=d1 x hx c7;have h2:=d1 y hy K
   have h3:({x,a,y} : FS (Fin p))∈F :=(show symmDiff ({a,x} : FS (Fin p)) {a,y}∪{a}={x,a,y} from
     fE2 fun u=>by
      by_cases A:u=a;· simp[A]
      by_cases O:u=x;· subst O;simp[mY,A,J]
      simp[mY,A,O]) ▸
     N h1 h2 (by simp) (by simp)
   exact d2 c7 J (nY K) (pair_comm a x▸h1) h3
  intro R hRB hRne
  induction R using Finset.induction_on with
  | empty=>simp at hRne
  | @insert k T c3 ih =>
   rcases T.eq_empty_or_nonempty with rfl|⟨r,V⟩
   · exact cA k (Z.2.2▸wB ⟨B,hBP,hRB (by simp)⟩)
   · have d3:=ih ((subset_insert k T).trans hRB) ⟨r,V⟩;have e1:r≠k:=fun e=>c3 (e▸V)
     have g8:=c4 r (hRB (mJ2 V)) k (hRB (by simp)) e1
     exact(show symmDiff T {r,k}∪{r}=insert k T from fE2 fun u=>by
      simp only[mW,mY,mN,mS];by_cases h1:u=r
      · rw[h1];simp[V,e1]
      · by_cases h2:u=k
        · rw[h2];simp[c3,e1.symm]
        · simp[h1,h2]) ▸
      N d3 g8 V (by simp)
 have a2:∀{B},B∈P→∀{E},E∈F→E⊆B→E.Nonempty→Even #E →∀ R⊆B,R.Nonempty→R∈F:=by
  intro B hBP E hEF hEB hEne ⟨m,hm⟩
  have c2(t:ℕ):∀ D∈F,D⊆B→#D=2*(t+1) →∃ a∈B,∃ b∈B,a≠b∧({a,b} : FS (Fin p))∈F:=by
   induction t with
   | zero =>
    intro D hDF hDB hDc;obtain⟨a,b,G,rfl⟩:=yT2 hDc;exact⟨a,hDB (by simp),b,hDB (by simp),G,hDF⟩
   | succ t ih =>
    intro D hDF hDB hDc;obtain⟨T,c0,ef⟩:=eS2 (s:=D) (n:=3) (by omega)
    obtain⟨a,cB⟩:=yC2 (by omega:0<#T);have d3:=b0 D hDF D hDF (dk c0 ⟨1,ef⟩)
    have fb:symmDiff D T∪{a}=insert a (D\T):=fE2 fun u=>by
     by_cases g:u=a;· simp[g]
     by_cases t:u∈T;· simp[mY,g,t,c0 t]
     simp[mY,g,t]
    exact ih _ (fb▸N hDF d3 (c0 cB) cB) (Finset.insert_subset_iff.mpr ⟨hDB (c0
     cB),sdiff_subset.trans hDB⟩)
     (by rw[cN (by simp[cB]),cQ2 c0,ef];omega)
  obtain⟨a,ha,b,hb,G,hp⟩:=c2 (m-1) E hEF hEB (by have:=hEne.card_pos;omega)
  exact aa hBP ha hb G hp
 let L:FS (FS (Fin p)) :=
  P.filter fun B=>2≤#B∧∀ S∈F,S⊆B→S.Nonempty→Odd #S
 have an:∀ B∈L,3≤#B∧∀ i∈B,d i=2:=fun B hBL=>by
  obtain⟨hBP,gk,cm⟩:=F1 hBL;have f1:3≤#B:=by
   by_contra gm;obtain⟨x,y,J,rfl⟩:=yT2 (by omega : #B=2)
   obtain⟨S,H,be,X,Y⟩:=ad hBP x (by simp) y (by simp);obtain⟨k,hk⟩:=cm S H be ⟨x,X⟩;have fZ:=cK2 be
   have gl:2≤#S:=cR J▸cK2 fun u C=>by
    rcases N1 C with rfl|h
    · exact X
    · exact S1 h▸Y
   rw[cR J] at fZ;omega
  refine⟨f1,fun i dm => ?_⟩
  have fj:2≤d i :=(F1 (show i∈zH d from Z.2.2▸wB ⟨B,hBP,dm⟩)).2;by_contra g0
  obtain⟨k,ep,fY⟩:=eN3 (by omega:1<#B) i;obtain⟨S,H,_,U,d0⟩:=ad hBP i dm k ep
  have e2:({i,k} : FS (Fin p))⊆B:=fun u C=>by
   rcases N1 C with rfl|h
   · exact dm
   · exact S1 h▸ep
  have fO:({i,k} : FS (Fin p))∈F:=b0 S H S H (eS (fun u C=>by
    rcases N1 C with rfl|h
    · exact U
    · exact S1 h▸d0)
   (by simp) (F2 ⟨mU i,by omega⟩))
  obtain⟨m,hm⟩:=cm _ fO e2 ⟨i,by simp⟩;rw[cR fY.symm] at hm;omega
 have bb:∀ B∈L,∀ R⊆B,Odd #R→R∈F:=fun B hBL=>by
  obtain⟨hBP,_,cm⟩:=F1 hBL
  have h4:∀{a b c v:Fin p},a≠b → a≠c → a≠v→b≠c→b≠v → c≠v →({a,b,c} : FS (Fin p))∈F→({b,c,v} : FS
   (Fin p))∈F →∀ x∈({a,b,c,v} : FS (Fin p)),∀ y∈({a,b,c,v} : FS (Fin p)),∀ z∈({a,b,c,v} : FS (Fin
   p)),x≠y→x≠z→y≠z →({x,y,z} : FS (Fin p))∈F :=fun A O g3 g4 g5 g6 m1 m2 _ hx _ hy _ hz =>
    e4 (@N) A O g3 g4 g5 g6 m1 m2 hx hy hz
  have eU:∀{c a b u v:Fin p},c≠a → c≠b → a≠b → c≠u → c≠v→u≠v →({c,a,b} : FS (Fin p))∈F→({c,u,v} : FS
   (Fin p))∈F →∀ x∈({c,a,b,u,v} : FS (Fin p)),∀ y∈({c,a,b,u,v} : FS (Fin p)),∀ z∈({c,a,b,u,v} : FS
   (Fin p)),x≠y→x≠z→y≠z →({x,y,z} : FS (Fin p))∈F :=fun f6 f7 G f8 f9 c6 h1 h2 =>
    eW (fun hA hB _ dw fQ=>N hA hB dw fQ) (@b1) (@h4) f6 f7 G f8 f9 c6 h1 h2
  have ba:∀ u∈B,∀ v∈B,u≠v →∃ w∈B,u≠w∧v≠w∧({u,v,w} : FS (Fin p))∈F:=fun u C v hv c6=>by
   obtain⟨S,H,be,ea,er⟩:=ad hBP u C v hv;obtain⟨m,hm⟩:=cm S H be ⟨u,ea⟩
   have h2:2≤#S:=cR c6▸cK2 fun q hq=>by
    rcases N1 hq with rfl|h
    · exact ea
    · exact S1 h▸er
   obtain⟨w,ev,g9⟩:=xM2 (s:={u,v}) (t:=S) (by rw[cR c6];omega)
   obtain⟨eA,eB⟩:w≠u∧w≠v:=by simpa using g9
   exact⟨w,be ev,eA.symm,eB.symm,b1 H ea er ev c6 eA.symm eB.symm⟩
  have c5:∀ x∈B,∀ y∈B,∀ z∈B,x≠y→x≠z→y≠z →({x,y,z} : FS (Fin p))∈F:=fun x hx y hy z hz J eb gd=>by
   obtain⟨w,_,gb,gc,h1⟩:=ba x hx y hy J;obtain⟨t,_,ga,gi,h2⟩:=ba x hx z hz eb
   exact eU J gb gc eb ga gi h1 h2 x (by simp) y (by simp) z (by simp) J eb gd
  exact e3 (fun r V=>cA r (Z.2.2▸wB ⟨B,hBP,V⟩)) c5 (fun hA hC dw fR=>N hA hC dw fR)
 have b2:F=xN ⟨P,Z,L,fB _ _,an⟩ :=eZ aB f4 cA Z (fB _ _) an
   (fun _ hBL=>(F1 hBL).2.2)
   (fun B hBP hBL h2=>bK fun g7=>hBL (F2 ⟨hBP,h2,fun E h1 h2' h3=>Nat.not_even_iff_odd.mp fun he=>g7
    ⟨E,h1,h2',h3,he⟩⟩))
   aA bb (fun hBP hEF hEB f3 f2=>a2 hBP hEF hEB f3 f2)
 exact⟨_,b2,fun _ hF'=>eY (hF'.symm.trans b2)⟩
private noncomputable def av {p} {d : Fin p → ℕ} (S : FS (Fin p))
 (X : MX (zA d) (zA d) CC) :MX (zA d) (zA d) CC :=
 ap S ((uV:FS (Fin p)).sort (· ≤ ·)) X
private lemma cn {p} {d : Fin p → ℕ} (S : FS (Fin p))
 {c : Type*} (s : FS c) (f : c → MX (zA d) (zA d) CC) :
 av S (∑ i∈s,f i)=∑ i∈s,av S (f i):=by
 suffices ∀ l:List (Fin p),ap S l (∑ i∈s,f i)=∑ i∈s,ap S l (f i) from this
   ((uV:FS (Fin p)).sort (· ≤ ·))
 intro l;induction l with
 | nil=>rfl
 | cons j l ih =>
  have e(g:c→MX (zA d) (zA d) CC):xH j (∑ i∈s,g i)=∑ i∈s,xH
   j (g i):=by
   clear ih;induction s using Finset.cons_induction with
   | empty=>simp[a9]
   | cons a t ha iht=>rw[Finset.sum_cons,Finset.sum_cons,ci,iht]
  simp only[ap,ih]
  split_ifs<;>simp[e,sum_sub_distrib]
private lemma aR {p} {d : Fin p → ℕ} {S T : FS (Fin p)}
 {Y : MX (zA d) (zA d) CC} (c : Y ∈ iT d T) :
 av S Y=if S=T then Y else 0:=by
 by_cases r:S=T
 · subst r;rw[iP rfl];suffices ∀ l:List (Fin p),ap S l Y=Y from this ((uV:FS (Fin p)).sort (· ≤ ·))
   intro l;induction l with
   | nil=>rfl
   | cons j l ih =>
    simp only[ap,ih];by_cases q:j∈S
    · rw[iP q,c.2.1 j q,bZ]
    · rw[iN q,c.2.2 j q]
 · rw[iN r];have z:∃ a:Fin p,(a∈S∧a∉T)∨(a∈T∧a∉S):=by
    by_contra w;apply r;ext j;exact⟨fun e=>bK fun h=>w ⟨j,oL ⟨e,h⟩⟩,fun h=>bK fun e=>w ⟨j,oR ⟨h,e⟩⟩⟩
   obtain⟨a,D⟩:=z;have C:a∈(uV:FS (Fin p)).sort (· ≤ ·) :=(mem_sort (· ≤ ·)).mpr (mU a)
   suffices ∀ l:List (Fin p),(a∈l → ap S l Y=0) ∧(ap S l Y=Y∨ap S l Y=0) from (this ((uV :FS (Fin
    p)).sort (· ≤ ·))).1 C
   intro l;induction l with
   | nil=>simp[ap]
   | cons j l ih =>
    have A:ap S (j :: l) Y=0∨ap S (j :: l) Y=Y:=by
     rcases ih.2 with u|v
     · simp only[ap,u]
       by_cases i:j∈S<;>by_cases o:j∈T
       · right;rw[iP i,c.2.1 j o,bZ]
       · left;rw[iP i,c.2.2 j o,bS2]
       · left;rw[iN i,c.2.1 j o]
       · right;rw[iN i,c.2.2 j o]
     · left;simp only[ap,v,a9,bS2,ite_self]
    refine⟨fun E => ?_,A.symm⟩
    rcases List.mem_cons.mp E with y|F
    · rcases ih.2 with u|v
      · simp only[ap,u];rcases D with ⟨e,h⟩|⟨e,h⟩
        · cases y;rw[iP e,c.2.2 a h,bS2]
        · cases y;rw[iN h,c.2.1 a e]
      · simp only[ap,v,a9,bS2,ite_self]
    · simp only[ap,ih.1 F,a9,bS2,ite_self]
private lemma dn {p} {d : Fin p → ℕ} (u : ∀ i, 1 ≤ d i)
 {L : SM RR (MX (zA d) (zA d) CC)}
 (e : ∀ X ∈ L, Xᴴ = -X)
 (h : ∀ (j : Fin p), ∀ G ∈ aF d j, ∀ X ∈ L, G * X - X * G ∈ L)
 {R : FS (Fin p)} (a : R ⊆ zH d)
 {X : MX (zA d) (zA d) CC} (q : X ∈ L) :
 av R X∈L∧av R X∈iT d R:=by
 obtain⟨f,c,l⟩:=cg u e h q;have o:av R X=f R:=by
  rw[l,cn,sG R]
  · rw[aR (c R (wP a)).2,iP rfl]
  · intro T hT hTR;rw[aR (c T hT).2,iN hTR.symm]
  · intro r;exact fE (r (wP a))
 rw[o];exact c R (wP a)
private lemma co {p} {d : Fin p → ℕ} (j : Fin p) (M : ∀ i : Fin p, MX (Fin (d i)) (Fin (d i)) CC) :
 xH j (zD M) =
  zD (update M j (((d j:CC)⁻¹*(M j).trace)•1)):=by
 ext x y;by_cases h:x j=y j
 · simp only[xH,iP h,zD]
   have e(a:Fin (d j)):(∏ i:Fin p,M i (update x j a i) (update y j a i)) =M j a a*∏ i∈uV.erase j,M i
    (x i) (y i):=by
    rw[←mQ univ _ (mU j),uS,uS];exact kA (M j a a * ·) (pC rfl fun i c=>by
     rw[uN (nM c),uN (nM c)])
   simp_rw[e,←uF];rw[←mQ univ _ (mU j),uS];simp only[sA3,mA2,h,↓reduceIte,qM,xO,trace,dG2,aX]
   congr 2;exact pC rfl fun i c=>by simp[uN (nM c)]
 · simp only[xH,iN h,zD];symm;refine pY (mU j) ?_
   simp[update_self,oN h]
private lemma e5 {p} {d : Fin p → ℕ} (R : FS (Fin p)) (c : CC)
 (M : ∀ i : Fin p, MX (Fin (d i)) (Fin (d i)) CC) :
 av R (c•zD M) =c•zD (fun i =>
   if i∈R then M i-((d i:CC)⁻¹*(M i).trace)•1
   else ((d i:CC)⁻¹*(M i).trace)•1):=by
 let N:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC:=fun i =>
  if i∈R then M i-((d i:CC)⁻¹*(M i).trace)•1
  else ((d i:CC)⁻¹*(M i).trace)•1
 have v(j:Fin p) (K:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC) (A B:MX (Fin (d j)) (Fin (d j))
  CC):zD (update K j A)-zD (update K j B) =zD (update K j (A-B)):=by
  ext x y;simp only[bA3,zD];rw[←mQ univ _ (mU j), ←mQ uV _ (mU j), ←mQ uV _ (mU j)]
  simp only[uS,bA3]
  have r(C:MX (Fin (d j)) (Fin (d j)) CC):∏ i∈uV.erase j,update K j C i (x i) (y i) =∏ i∈uV.erase
   j,K i (x i) (y i):=
   pC rfl fun i H=>by simp[uN (nM H)]
  rw[r A,r B,r (A-B),bX]
 suffices ∀ l:List (Fin p),l.Nodup → ap R l (c•zD M) =
   c•zD (fun i=>if i∈l then N i else M i) by
  have h:=this _ ((uV:FS (Fin p)).sort_nodup (· ≤ ·))
  have z(i:Fin p):i∈(uV:FS (Fin p)).sort (· ≤ ·):=(mem_sort (· ≤ ·)).mpr (mU i)
  simpa[av,z,N] using h
 intro l;induction l with
 | nil=>intro _;simp[ap]
 | cons j l ih =>
  intro G;obtain⟨F,E⟩:=List.nodup_cons.mp G
  let K:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC:=fun i=>if i∈l then N i else M i
  have q:K j=M j:=iN F;have u:update K j (N j)=(fun i=>if i∈j :: l then N i else M i):=by
   ext i a b;by_cases e:i=j
   · subst e;simp
   · simp[K,e]
  simp only[ap,ih E,bx,co];by_cases o:j∈R
  · rw[iP o,←smul_sub];have w:K=update K j (M j):=funext fun i=>by
     by_cases e:i=j;· subst e;simp[q]
     · simp[e]
    have D:zD K - zD (update K j (((d j:CC)⁻¹*(K j).trace)•1)) =
     zD (update K j (M j-((d j:CC)⁻¹*(M j).trace)•1)):=by
     rw[q,←v,←w]
    change c•(zD K - zD (update K j (((d j:CC)⁻¹*(K j).trace)•1)))=_
    rw[D,←(iP o:N j=_),u]
  · rw[iN o];change c•zD (update K j (((d j:CC)⁻¹*(K j).trace)•1))=_;rw[q,←(iN o:N j=_),u]
private lemma bf {p} {d : Fin p → ℕ} (u : ∀ i, 1 ≤ d i) {S : FS (Fin p)}
 (A : ∀ i : Fin p, MX (Fin (d i)) (Fin (d i)) CC)
 (q : ∀ i, (A i)ᴴ = A i)
 (r : ∀ i ∈ S, (A i).trace = 0)
 (h : ∀ i ∉ S, A i = 1) :
 I•zD A∈iT d S:=by
 refine⟨?_,?_,?_⟩
 · ext x y;simp only[cT,sA3,nA2,qM,star_mul,rD,conj_I,zD,map_prod]
   have v:(∏ i:Fin p,(starRingEnd CC) (A i (y i) (x i))) =
    ∏ i:Fin p,A i (x i) (y i):=pC rfl fun i _=>by
    simpa[conjTranspose_apply] using cF (cF (q i) (x i)) (y i)
   rw[v];ring
 · intro j c;rw[bx,co,r j c,xZ2,zS2];ext x y;simp only[sA3,zA2,qM,zD]
   exact mP2 _ (pY (mU j) (by simp))
 · intro j c;have l:(d j:CC)≠0:=Z2 (by have:=u j;omega)
   rw[bx,co,h j c];have o:(1:MX (Fin (d j)) (Fin (d j)) CC).trace=(d j:CC):=by simp
   rw[o,iV l,oS];congr 1
   have:update A j 1=A:=by
    ext i a b;by_cases e:i=j
    · subst e;simp[h i c]
    · simp[uN e]
   rw[this]
private def az (m : ℕ) :MX (Fin m) (Fin m) CC := diagonal fun a=>if a.1=0 then 1 else if a.1=1 then
 -1 else 0
private lemma bl (m : ℕ) : (az m)ᴴ=az m∧(2≤m→(az m).trace=0) := ⟨xE fun i j=>by
  by_cases h:i=j
  · subst h;simp only[az,cT,dE];split_ifs<;>simp
  · simp[az,conjTranspose_apply,diagonal_apply_ne,h,nY h],
  fun hm=>by
   let c:Fin m:=⟨0,by omega⟩;let l:Fin m:=⟨1,by omega⟩;simp only[az,rD2]
   rw[←aQ _ _ (mU c), ←aQ _ _ (wE ⟨by simp[c,l,fX2],mU l⟩),sZ fun a o=>by
     simp[show a.1≠0 from fun e=>nM (oM o) (fX e),show a.1≠1 from fun e=>nM o (fX e)]]
   simp[c,l]⟩
private lemma dp {p} {d : Fin p → ℕ} (hd : ∀ i, 1 ≤ d i)
 {S T R : FS (Fin p)} (hS : S ⊆ zH d) (hT : T ⊆ zH d)
 (hR : R ∈ aY d S T) :
 ∃ X∈iT d S,∃ Y∈iT d T,av R (X*Y-Y*X)≠0:=by
 rw[bj] at hR;obtain⟨bb,ad,cf⟩:=hR
 have c6:∃ Im Ip:FS (Fin p),DJ Im Ip∧Im∪Ip=R∩(S∩T)∧Odd #Im∧Ip⊆zK d:=by
  by_cases c3:Odd (R∩(S∩T)).card
  · exact⟨R∩(S∩T),∅,Finset.disjoint_empty_right _,Finset.union_empty _,c3,qB _⟩
  · rcases cf with ⟨G,ev⟩|ho
    · obtain⟨c1,dw⟩:=K1 ev;have cm:Even (R∩(S∩T)).card:=not_odd_iff_even.mp c3
      have eA:1≤(R∩(S∩T)).card:=wC2 ⟨G,c1⟩;have a2:((R∩(S∩T)).erase G).card=(R∩(S∩T)).card-1 :=cD c1
      have aA:Odd ((R∩(S∩T)).erase G).card:=by
       rw[a2];rcases cm with ⟨k,F⟩;exact⟨k-1,by omega⟩
      exact⟨(R∩(S∩T)).erase G,{G},dR2.mpr (nR3 G _),by
       rw[Finset.union_comm,←Finset.insert_eq,iE3 c1],aA,sU3 dw⟩
    · exact fE (c3 ho)
 obtain⟨Im,Ip,cj,U,an,aB⟩:=c6
 have H:Im⊆S∩T:=(Finset.subset_union_left.trans U.subset).trans inter_subset_right
 have C:∀ i∈S∪T,2≤d i:=fun i D=>by
  have:i∈zH d:=by
   rcases mW.mp D with h|h
   · exact hS h
   · exact hT h
  exact(F1 this).2
 let z (m:ℕ):MX (Fin m) (Fin m) CC:=of fun a b =>if (a.1=0∧b.1=1)∨(a.1=1∧b.1=0) then 1 else 0
 let q (m:ℕ):MX (Fin m) (Fin m) CC:=of fun a b =>
  if a.1=0∧b.1=1 then -I else if a.1=1∧b.1=0 then I else 0
 let l:=az;let E (m:ℕ):MX (Fin m) (Fin m) CC :=
  diagonal fun a=>if a.1=0∨a.1=1 then 1 else 0
 have b2 m:(z m)ᴴ=z m:=xE fun a b=>by
  simp only[z,cT,fA,apply_ite star,star_one,sZ2];exact if_congr (by tauto) rfl rfl
 have ba m:(q m)ᴴ=q m:=xE fun a b=>by
  simp only[q,cT,fA];by_cases o:b.1=0∧a.1=1;· rw[iP o,iN (by omega),iP ⟨o.2,o.1⟩];simp
  by_cases w:b.1=1∧a.1=0;· rw[iN o,iP w,iP ⟨w.2,w.1⟩];simp
  rw[iN o,iN w,iN (by tauto),iN (by tauto),sZ2]
 have ac m:(l m)ᴴ=l m:=(bl m).1;have P{m}:2≤m→(l m).trace=0:=(bl m).2
 have c4:∀ m,(z m).trace=0:=fun _=>sZ fun _ _=>iN (by omega)
 have c5:∀ m,(q m).trace=0:=fun _ =>sZ fun _ _=>by dsimp[q];rw[iN (by omega),iN (by omega)]
 have ab:∀{m},2≤m→(E m).trace=2:=fun{m} hm=>by
  let e0:Fin m:=⟨0,by omega⟩;let e1:Fin m:=⟨1,by omega⟩;simp only[E,rD2]
  rw[←aQ _ _ (mU e0), ←aQ _ _ (wE ⟨by simp[e0,e1,fX2],mU e1⟩),sZ fun a ha=>iN (by
    rintro(h|h);exacts[nM (oM ha) (fX h),nM ha (fX h)])];norm_num[e0,e1]
 have d1:∀{m},2≤m→z m*q m=I•l m:=fun{m} hm =>
  xE fun a b=>by
   simp only[mP3,sA3,qM,z,q,l,az,fA,dA,fX2];by_cases N:a.1=0
   · rw[sG ⟨1,by omega⟩ (fun k _ F=>by
      rw[iN (by have:k.1≠1:=fun e=>F (fX e);omega),zX]) (by simp)]
     by_cases b0:b.1=0<;>simp[N,b0,eq_comm]
   · by_cases o:a.1=1
     · rw[sG ⟨0,by omega⟩ (fun k _ F=>by
        rw[iN (by have:k.1≠0:=fun e=>F (fX e);omega),zX]) (by simp)]
       by_cases b1:b.1=1<;>simp[o,b1,eq_comm]
     · simp[N,o]
 have ea:∀{m},2≤m→q m*z m=(-I)•l m:=fun{m} hm=>by
  simpa[conjTranspose_mul,conjTranspose_smul,b2,ba,ac] using kA Matrix.conjTranspose (d1 hm)
 have d2 m:l m*l m=E m:=by
  simp only[l,az,E,dG];exact kA diagonal (funext fun a=>by
   by_cases N:a.1=0;· simp[N]
   by_cases o:a.1=1<;>simp[N,o])
 let A:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC:=fun i =>
  if i∈Im then z (d i) else if i∈S then l (d i) else 1
 let B:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC:=fun i =>
  if i∈Im then q (d i) else if i∈T then l (d i) else 1
 have be:I•zD A∈iT d S:=by
  refine bf hd A (fun i => ?_) (fun i V => ?_) (fun i V => ?_)
  · dsimp only[A];split_ifs<;>simp[b2,ac]
  · dsimp only[A];split_ifs
    · exact c4 _
    · exact P (C i (uL2 T V))
  · have:i∉Im:=fun h=>V (K1 (H h)).1
    simp[A,this,V]
 have bt:I•zD B∈iT d T:=by
  refine bf hd B (fun i => ?_) (fun i W => ?_) (fun i W => ?_)
  · dsimp only[B];split_ifs<;>simp[ba,ac]
  · dsimp only[B];split_ifs
    · exact c5 _
    · exact P (C i (uR2 S W))
  · have:i∉Im:=fun h=>W (K1 (H h)).2
    simp[B,this,W]
 refine⟨I•zD A,be,I•zD B,bt,?_⟩
 let M:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC:=fun i =>
  if i∈Im then l (d i)
  else if i∈S∩T then E (d i)
  else if i∈S∪T then l (d i)
  else 1
 have a1(c:CC):zD (fun i=>if i∈Im then c•M i else M i)=c ^ #Im•zD M:=by
  ext x y;simp only[zD,sA3,qM];rw[←pF2 univ (· ∈ Im), ←pF2 uV (· ∈ Im)]
  have er:uV.filter (· ∈ Im)=Im:=by ext i;simp
  rw[er]
  have hl:∏ i∈Im,(if i∈Im then c•M i else M i) (x i) (y i) =c ^ #Im*∏ i∈Im,M i (x i) (y i):=by
   trans ∏ i∈Im,(c*M i (x i) (y i))
   · exact pC rfl fun i D=>by simp[D]
   · rw[pM,pR]
  have hr:∏ i∈uV.filter (fun i=>i∉Im),(if i∈Im then c•M i else M i) (x i) (y i) =∏ i∈uV.filter (fun
   i=>i∉Im),M i (x i) (y i) :=
   pC rfl fun i D=>by simp[(F1 D).2]
  rw[hl,hr,aX]
 have ek:(fun i=>A i*B i)=fun i=>if i∈Im then I•M i else M i:=funext fun i=>by
  by_cases h:i∈Im;· simp[A,B,M,h,d1 (C i (uL2 T (K1 (H h)).1))]
  by_cases a:i∈S<;>by_cases b:i∈T<;>simp[A,B,M,h,a,b,d2]
 have ep:(fun i=>B i*A i)=fun i=>if i∈Im then (-I)•M i else M i:=funext fun i=>by
  by_cases h:i∈Im;· simp[A,B,M,h,ea (C i (uL2 T (K1 (H h)).1))]
  by_cases a:i∈S<;>by_cases b:i∈T<;>simp[A,B,M,h,a,b,d2]
 let Z:CC := -(I ^ #Im-(-I) ^ #Im)
 have c7:(I•zD A)*(I•zD B) - (I•zD B)*(I•zD A)=Z•zD M:=by
  rw[smul_mul_smul_comm,smul_mul_smul_comm,Complex.I_mul_I,tensorProd_mul,tensorProd_mul,ek,ep,a1,
   a1]
  ext x y;simp[Z];ring
 have aa:Z≠0:=by
  rcases an with ⟨k,F⟩
  have e2:(-I) ^ #Im = -(I ^ #Im):=by rw[F,neg_pow,Odd.neg_one_pow ⟨k,rfl⟩,neg_one_mul]
  have eb:I ^ #Im≠0:=pow_ne_zero _ iZ;simp only[Z,e2,sub_neg_eq_add,←two_mul,neg_ne_zero]
  exact mN3 tZ eb
 rw[c7,e5];let O:zA d:=fun i =>
  if D:i∈Ip then ⟨2,by have:=(F1 (aB D)).2;omega⟩
  else ⟨0,by have:=hd i;omega⟩
 intro d3;have eg:=cF (cF d3 O) O;simp only[sA3,zA2,qM,zD] at eg
 refine(mN3 aa (pN3 fun i _ => ?_)) eg
 have d4:(d i:CC)≠0:=Z2 (by have:=hd i;omega)
 by_cases r:i∈Im
 · have v:i∈R:=(K1 (U.subset (uL2 Ip r))).1;have d0:i∉Ip:=D1 cj r
   have dm:2≤d i:=C i (uL2 T (K1 (H r)).1);simp only[iP v,M,iP r,P dm,xZ2,zS2,bZ];simp[l,az,O,d0]
 · by_cases J:i∈Ip
   · have cA:i∈R∩(S∩T):=U.subset (uR2 Im J);obtain⟨v,u⟩:=K1 cA;have eB:3≤d i:=(F1 (aB J)).2
     simp only[iP v,M,iN r,iP u,ab (by omega:2≤d i),O,dP J,bA3,sA3,mA2,↓reduceIte,qM,xO,E,dA]
     rw[iN (by omega),zero_sub,neg_ne_zero];exact mN3 (inv_ne_zero d4) tZ
   · by_cases u:i∈S∩T
     · have c2:i∉R:=fun v=>by
        have:i∈Im∪Ip:=U.symm.subset (K2 ⟨v,u⟩)
        rcases mW.mp this with h|h<;>[exact r h;exact J h]
       have dm:2≤d i:=C i (uL2 T (K1 u).1)
       simp only[iN c2,M,iN r,iP u,ab dm,sA3,mA2,↓reduceIte,qM,xO];exact mN3 (inv_ne_zero d4) tZ
     · by_cases K:i∈S∪T
       · have cB:i∈symmDiff S T:=by
          rw[mY];rcases mW.mp K with o|w
          · exact oL ⟨o,fun w=>u (K2 ⟨o,w⟩)⟩
          · exact oR ⟨w,fun o=>u (K2 ⟨o,w⟩)⟩
         have v:i∈R:=ad cB;simp only[iP v,M,iN r,iN u,iP K,P (C i K),xZ2,zS2,bZ];simp[l,az,O,J]
       · have c2:i∉R:=fun v=>K (bb v)
         have ef:(1:MX (Fin (d i)) (Fin (d i)) CC).trace=(d i:CC):=by simp
         simp only[iN c2,M,iN r,iN u,iN K,ef,iV d4,oS,oE];exact nO
/-- Real Lie subalgebra attached to `mp`. -/
noncomputable def markedPartitionLieAlg {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Submodule ℝ (Matrix (TensorIdx d) (TensorIdx d) ℂ) :=
  ⨆ S ∈ markedPartitionFamily mp, isotypicSubmodule d S
open Mathoverflow158540 renaming markedPartitionLieAlg -> xP
private lemma dq {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i) {S : FS (Fin p)} (o : S ⊆ zH d) :
 ∃ X∈iT d S,X≠0 := ⟨I•zD fun i=>if i∈S then az (d i) else 1, bf a _
   (fun i=>by split_ifs<;>simp[(bl _).1])
   (fun i c=>by rw[iP c];exact(bl _).2 (F1 (o c)).2)
   (fun _ h=>iN h),
  fun l=>by
   have e:=cF (cF l fun i=>⟨0,a i⟩) fun i=>⟨0,a i⟩
   simp only[sA3,zD,qM,zA2] at e;exact mN3 iZ (pN3 fun i _=>by
    by_cases h:i∈S<;>simp[h,az]) e⟩
private lemma bg {p} {d : Fin p → ℕ} (y : ∀ i, 1 ≤ d i)
 (mp : zN d) (S : FS (Fin p)) (w : S ⊆ zH d) :
 xM d S≤xP mp↔S∈xN mp:=by
 refine⟨fun v => ?_,fun q=>le_biSup (fun T=>xM d T) q⟩
 obtain⟨X,c,o⟩:=dq y w;have u:X∈xP mp:=v c
 have e:∀ Z∈xP mp,S∉xN mp → av S Z=0:=fun Z hZ hnS=>by
  refine iSup_induction (fun T=>⨆ (_:T∈xN mp),xM d T) (motive:=fun
   Z=>av S Z=0) hZ
   (fun T Z hZT => ?_)
   (by simpa using aR (S:=S) (xM d S).zero_mem)
   (fun U V hU hV => ?_)
  · by_cases a:T∈xN mp
    · simp only[ciSup_pos a] at hZT;have r:S≠T:=(fun h=>hnS (h▸a));rw[aR hZT,iN r]
    · simp only[a,iSup_false,sB] at hZT;subst hZT
      suffices ∀ l:List (Fin p),ap S l (0:MX (zA d) (zA d) CC)=0 from this
        ((uV:FS (Fin p)).sort (· ≤ ·))
      intro l;induction l with
      | nil=>rfl
      | cons j l ih=>simp[ap,ih,a9]
  · have:U+V=∑ b:Fin 2,(if b=0 then U else V):=by simp[Fin.sum_univ_two]
    rw[this,cn];simp[hU,hV]
 by_contra hnS
 have:=e X u hnS
 rw[aR c,iP rfl] at this;exact o this
private theorem bV {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i)
 (L : SM RR (MX (zA d) (zA d) CC))
 (r : ∀ X ∈ L, Xᴴ = -X)
 (Z : I • (1 : MX (zA d) (zA d) CC) ∈ L)
 (D : ∀ j : Fin p, aF d j ⊆ (L : Set _))
 (C : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) :
 ∃! mp:zN d,L=xP mp:=by
 have v:∀(j:Fin p),∀ G∈aF d j,∀ X∈L,G*X-X*G∈L :=fun j G hG X hX=>C G (D j hG) X hX
 let _:DecidablePred (fun S:FS (Fin p)=>xM d S≤L) :=
  Classical.decPred _
 let F:FS (FS (Fin p)) :=
  (zH d).powerset.filter fun S=>xM d S≤L
 have q:∀{S},S⊆zH d →(S∈F↔∃ X∈L,X∈iT d S∧X≠0):=fun{S} hS=>by
  simp only[F,mF,mP,hS,tA2];refine⟨fun b0 => ?_,fun⟨X,w,l,u⟩ Y hYS =>
   bL a r v hS l u w hYS⟩
  obtain⟨X,l,u⟩:=dq a hS;exact⟨X,b0 l,l,u⟩
 have aa:ck d F:=by
  refine⟨fB _ _,?_,?_,?_⟩
  · rw[q (qB _)];exact⟨I•1,Z,(tensorProd_one d)▸bf a _ (fun _=>jO) (by simp) (fun _ _=>rfl),
     fun z=>by simpa using cF (cF z fun i=>⟨0,a i⟩) fun i=>⟨0,a i⟩⟩
  · intro j U;rw[q (sU3 U)];obtain⟨M,ab⟩:=bl (d j);have O:=ab (F1 U).2
    have P:ag j (I•az (d j)) =I•zD (fun i=>if i=j then az (d i) else 1):=xE fun x y=>by
     simp only[ag,zD,sA3,qM]
     rw[←mQ _ _ (mU j), ←mQ uV (fun i=>(if i=j then az (d i) else 1) (x i) (y i)) (mU j),dP rfl,iP
      rfl];dsimp only;rw[sA3,qM,aX]
     exact kA _ (kA _ (pC rfl fun i o=>by
      have h:=nM o;rw[dN h,iN h]))
    exact⟨_,D j ⟨_,by simp[conjTranspose_smul,M],by simp[O],rfl⟩,P▸bf a _ (fun i=>by
       by_cases h:i=j;· (subst h;simpa using M)
       · simp[h])
      (fun i o=>by cases S1 o;simp[O])
      (fun i o=>iN (Finset.notMem_singleton.mp o)),
     fun z=>by
      have V:=cF (cF (P▸z) fun i=>⟨0,a i⟩) fun i=>⟨0,a i⟩
      simp only[sA3,zA2,qM,zD] at V;exact mN3 iZ (pN3 fun i _=>by
       by_cases h:i=j<;>simp[h,az]) V⟩
  · intro S hSF T hTF R hR;have c:S⊆zH d:=yP2 (F1 hSF).1
    have K:T⊆zH d:=yP2 (F1 hTF).1
    have J:R⊆zH d :=(bj.mp hR).1.trans (union_subset c K)
    have ad:xM d S≤L:=(F1 hSF).2;have an:xM d T≤L:=(F1 hTF).2
    obtain⟨X,l,Y,aA,b1⟩:=dp a c K hR;have a1:X*Y-Y*X∈L:=C X (ad l) Y (an aA)
    obtain⟨b2,ba⟩:=dn a r v J a1;exact(q J).mpr ⟨av R (X*Y-Y*X),b2,ba,b1⟩
 obtain⟨mp,a2,W⟩:=cl d aa
 have E(e:zN d):L=xP e↔F=xN e:=by
  constructor
  · intro aB;ext S;by_cases c:S⊆zH d
    · simp only[F,mF,mP,c,tA2,aB,bg a e S c]
    · have h1:S∉F:=fun h=>c (yP2 (F1 h).1)
      have h2:S∉xN e:=(fun h =>c (yP2 (F1 h).1));simp[h1,h2]
  · intro H;apply lT
    · intro X w;obtain⟨f,A,rfl⟩:=cg a r v w;refine Submodule.sum_mem _ fun S hSp => ?_
      by_cases N:f S=0
      · simp[N]
      · have c:S⊆zH d:=yP2 hSp
        have hSF:S∈xN e :=H▸(q c).mpr ⟨f S,(A S hSp).1,(A S hSp).2,N⟩
        exact le_biSup (fun T=>xM d T) hSF (A S hSp).2
    · refine iSup₂_le fun S hSm => ?_
      have hSF:S∈F:=H.symm▸hSm;exact(F1 hSF).2
 exact⟨mp,(E mp).mpr a2,fun e ac=>W e ((E e).mp ac)⟩
private noncomputable def aN {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))} (u : ∀ i, 1 ≤ d i)
 (a : (P : Set (FS (Fin p))).PairwiseDisjoint id)
 (e : ∀ i, i ∉ P.biUnion id → d i = 1) :
 zA d≃((B:P)→zB d B.1) where
 toFun x B i:=x i.1
 invFun f i :=if h:∃ B:P,i∈B.1 then f h.choose ⟨i,h.choose_spec⟩ else ⟨0,u i⟩
 left_inv x:=funext fun i=>by
  by_cases h:∃ B:P,i∈B.1
  · dsimp only;simp only[dP h]
  · simp only[dN h];have h1:d i=1:=e i (by
     intro v;obtain⟨B,l,o⟩:=yB v;exact h ⟨⟨B,l⟩,o⟩)
    exact fX (by have:=(x i).2;omega)
 right_inv f:=funext fun B=>funext fun i=>by
  have h:∃ B':P,i.1∈B'.1:=⟨B,i.2⟩;simp only[dP h];have c:h.choose=B:=sX (by
   by_contra r;exact D1 (a h.choose.2 B.2 r) h.choose_spec i.2)
  have:∀(C:P) (_:h.choose=C) (q:i.1∈C.1),
   f h.choose ⟨i.1,h.choose_spec⟩=f C ⟨i.1,q⟩:=by rintro _ rfl _;rfl
  exact this B c i.2
private lemma au {p} {d : Fin p → ℕ} (e : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (c : zL (zH d) P)
 (i : Fin p) (a : i ∉ P.biUnion id) :d i=1:=by
 rw[c.2.2] at a;simp only[zH,mF,mU,tA2] at a
 have:=e i;omega
private lemma bm {p} {d : Fin p → ℕ} (q : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (a : (P : Set (FS (Fin p))).PairwiseDisjoint id)
 (c : ∀ i, i ∉ P.biUnion id → d i = 1) :
 yP P (fun B:P=>(1:MX (zB d B.1) (zB d B.1) CC))=1:=by
 let e:=aN q a c;ext x y;by_cases h:x=y
 · subst h;simp[zE]
 · rw[oN h];have l:e x≠e y:=(fun r=>h (e.injective r));obtain⟨B,o⟩:=V1 l;exact pY (mU B) (oN o)
private lemma aZ {p} {d : Fin p → ℕ} (l : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (a : (P : Set (FS (Fin p))).PairwiseDisjoint id)
 (c : ∀ i, i ∉ P.biUnion id → d i = 1)
 (M N : (B : P) → MX (zB d B.1) (zB d B.1) CC) :
 yP P M*yP P N=yP P (fun B=>M B*N B):=by
 let e:=aN l a c;ext x y;simp only[mP3,zE,←pM];rw[←e.symm.sum_comp]
 have h(f:(B:P)→zB d B.1):(∏ B:P,M B (fun i=>x i.1) (fun i=>e.symm f i.1) *N B (fun i=>e.symm
  f i.1) (fun i=>y i.1)) =(∏ B:P,M B (fun i=>x i.1) (f B)*N B (f B) (fun i=>y i.1)):=
  pC rfl fun B _=>by
   have:(fun i:B.1=>e.symm f i.1)=f B:=cF (aS e f) B
   rw[this]
 simp_rw[h];exact(pS fun B k=>M B (fun i=>x i.1) k*N B k (fun i=>y i.1)).symm
private lemma bn {p} {d : Fin p → ℕ} (P : FS (FS (Fin p)))
 (M : (B : P) → MX (zB d B.1) (zB d B.1) CC) :
 (yP P M)ᴴ=yP P (fun B=>(M B)ᴴ):=by
 ext x y;simp[zE,conjTranspose_apply]
private lemma bz {p} {d : Fin p → ℕ} (e : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (a : (P : Set (FS (Fin p))).PairwiseDisjoint id)
 (c : ∀ i, i ∉ P.biUnion id → d i = 1)
 {M : (B : P) → MX (zB d B.1) (zB d B.1) CC}
 (h : ∀ B, M B ∈ UG (zB d B.1) CC) :
 yP P M∈UG (zA d) CC:=by
 rw[uJ,sT,bn,aZ e a c]
 have:(fun B:P=>(M B)ᴴ*M B)=fun _=>1 :=funext fun B=>J1 (h B)
 rw[this,bm e a c]
private noncomputable def ay {n : Type*} [FT n] [DE n] {U : MX n n CC} (a : U ∈ UG n CC) : MG n CC
 := ⟨U,Uᴴ,yU a,J1 a⟩
private lemma aU {n : Type*} [FT n] [DE n]
 {z : CC} (e : ‖z‖ = 1) {U : MX n n CC} (c : U ∈ UG n CC) :
 z•U∈UG n CC:=by
 have a:star z*z=1:=by rw[rD,xC2,kJ,nS,e];norm_num
 rw[uJ,sT,jS,smul_mul_smul_comm,a,oS];exact J1 c
private lemma bW {p} {d : Fin p → ℕ} {B : FS (Fin p)} (e : ∀ i ∈ B, d i = 2) : zP d B∈UG
 (zB d B) CC ∧ (zP d B)ᵀ=((-1:CC) ^ #B)•zP d B ∧ (zP d B)ᴴ=(zP
 d B)ᵀ ∧zP d B*zP d B=((-1:CC) ^ #B)•1:=by
 let a:zB d B→zB d B:=fun u i =>⟨1-(u i).1,by have:=e i.1 i.2;omega⟩
 have l:Function.Involutive a:=fun u=>funext fun i=>fX (by
  have:=e i.1 i.2;have:=(u i).2;dsimp[a];omega)
 let c:zB d B→CC:=fun u =>∏ i:B,if (u i).1=0 then (1:CC) else -1
 have o(u v:zB d B):zP d B u v=if v=a u then c u else 0:=by
  by_cases h:v=a u
  · subst h;rw[iP rfl];refine pC rfl fun i _ => ?_
    have J:=e i.1 i.2;have O:=(u i).2;dsimp only[a];by_cases r:(u i).1=0
    · simp[r]
    · have y:(u i).1=1:=(by omega);simp[y]
  · rw[iN h];obtain⟨i,N⟩:=V1 h;refine pY (mU i) ?_
    have J:=e i.1 i.2;have O:=(u i).2;have E:=(v i).2;have U:(v i).1≠1-(u i).1:=fun M=>N (fX M)
    rw[iN (by omega),iN (by omega)]
 have z u:c (a u)=(-1:CC) ^ #B*c u:=by
  have:∀ i:B,(if (a u i).1=0 then (1:CC) else -1) =(-1:CC)*(if (u i).1=0 then 1 else -1):=fun i=>by
   have:=e i.1 i.2;have:=(u i).2;dsimp[a];by_cases r:(u i).1=0
   · simp[r]
   · have y:(u i).1=1:=(by omega);simp[y]
  simp only[c,this,pM,pR,cU,card_coe]
 have G u:c u*c u=1:=by
  simp only[c,←pM]
  exact pO fun i _=>by split_ifs<;>norm_num
 have F u:star (c u)=c u:=by
  simp only[c,rD,map_prod]
  exact pC rfl fun i _=>by by_cases h:(u i).1=0<;>simp[h]
 have D:(zP d B)ᵀ=((-1:CC) ^ #B)•zP d B:=by
  ext u v;simp only[tA,sA3,qM,o];by_cases h:u=a v
  · have q:v=a u:=by rw[h,l]
    rw[iP h,iP q,h,z,←aX,←pow_add,←two_mul,Even.neg_one_pow ⟨#B,by ring⟩,oX]
  · have q:v≠a u:=(fun E=>h (by rw[E,l]));simp[h,q]
 have A:(zP d B)ᴴ=(zP d B)ᵀ:=by ext u v;simp only[cT,tA,o,apply_ite star,F,sZ2]
 have C:zP d B*zP d B=((-1:CC) ^ #B)•1:=by
  ext u v;simp only[mP3,o,sA3,qM,mA2];rw[sG (a u)]
  · simp only[↓reduceIte,z];by_cases h:v=a (a u)
    · rw[iP h,show u=v from by rw[h,l],iP rfl,mul_left_comm,G,xO]
    · rw[iN h,iN (fun huv:u=v=>h (by rw[←huv,l])),xZ2,xZ2]
  · intro w _ P;simp[P]
  · intro K;exact fE (K (mU _))
 have H:zP d B∈UG (zB d B) CC:=by
  rw[uJ,sT,A,D,sU,C,sS2,←pow_add, ←two_mul,Even.neg_one_pow ⟨#B,by ring⟩,oS]
 exact⟨H,D,A,C⟩
private lemma bY {p} {d : Fin p → ℕ} {B : FS (Fin p)} (e : ∀ i ∈ B, d i = 2) : (1:MX (zB d B)
 (zB d B) CC)∈zQ d B ∧ (∀{U V},U∈zQ d
 B→V∈zQ d B → U*V∈zQ d B) ∧
 (∀{U},U∈zQ d B →
  Uᴴ∈zQ d B):=by
 obtain⟨o,_,h,l⟩:=bW e;refine⟨⟨qO _,by simp⟩,fun{U V} ⟨hUu,hUJ⟩ ⟨hVu,hVJ⟩=>⟨mM _ hUu hVu,by
   calc
    (U*V)ᵀ*zP d B*(U*V) = Vᵀ*(Uᵀ*zP d B*U)*V:=by
     simp only[tM,mA]
    _=zP d B:=by rw[hUJ,hVJ]⟩,
  fun{U} ⟨hUu,hUJ⟩ => ?_⟩
 have a:Uᴴ∈UG (zB d B) CC :=U2 (by
   simpa[sT] using J1 hUu)
 refine⟨a,?_⟩
 have c:Uᴴᵀ*Uᵀ=1:=by rw[←tM,←sT,yU hUu,tO]
 calc
  Uᴴᵀ*zP d B*Uᴴ = Uᴴᵀ*(Uᵀ*zP d B*U)*Uᴴ:=by
   rw[hUJ]
  _=(Uᴴᵀ*Uᵀ)*zP d B*(U*Uᴴ):=by simp only[mA]
  _=zP d B:=by rw[c,←sT,yU hUu,oM2,mO]
private lemma bd {p} {d : Fin p → ℕ} {B : FS (Fin p)} {b : Bool} (z : b = true → ∀ i ∈ B, d i = 2) :
 zS d B b⊆(UG (zB d B) CC:Set _) ∧ IsClosed (zS d B b) ∧ (1:MX
 (zB d B) (zB d B) CC)∈zS d B b ∧ (∀{U V},U∈zS d B
 b→V∈zS d B b → U*V∈zS d B b) ∧
 (∀{U},U∈zS d B b→Uᴴ∈zS d B b):=by
 have e:IsClosed (UG (zB d B) CC :
  Set (MX (zB d B) (zB d B) CC)):=by
  have:(UG (zB d B) CC :Set (MX (zB d B) (zB d B) CC)) ={U | U*Uᴴ=1∧Uᴴ*U=1}:=by
   ext U;exact⟨fun h=>⟨yU h,J1 h⟩,fun h=>U2 h.1⟩
  rw[this];exact(isClosed_eq (cI.mul cI.matrix_conjTranspose) cK).inter
   (isClosed_eq (cI.matrix_conjTranspose.mul cI) cK)
 have l:∀{U:MX (zB d B) (zB d B) CC},U∈UG (zB d B) CC→U.det=1→Uᴴ.det=1 :=
  fun{U} hU hd1=>by
   have:=kA Matrix.det (yU hU)
   rwa [dM,hd1,oX,dO] at this
 have o:IsClosed (zQ d B) :=e.inter (isClosed_eq ((cI.matrix_transpose.mul
  cK).mul cI) cK)
 have q:IsClosed {U:MX (zB d B) (zB d B) CC | U.det=1} :=isClosed_eq cI.matrix_det cK
 cases b with
 | false =>
  simp only[zS,bF2,↓reduceIte]
  exact⟨fun U h=>h.1,e.inter q,⟨qO _,dO⟩,fun c w=>⟨mM _ c.1 w.1,by
   rw[dM,c.2,w.2,xO]⟩,fun h=>⟨U2 (by simpa[sT] using J1 h.1),l h.1 h.2⟩⟩
 | true =>
  obtain⟨c,u,r⟩:=bY (z rfl);by_cases v:Odd #B
  · simp only[zS,↓reduceIte,v];exact⟨fun U h=>h.1,o,c,u,r⟩
  · simp only[zS,↓reduceIte,v]
    exact⟨fun U h=>h.1.1,o.inter q,⟨c,dO⟩,fun a y=>⟨u a.1 y.1,by
     rw[dM,a.2,y.2,xO]⟩,fun a=>⟨r a.1,l a.1.1 a.2⟩⟩
private lemma e6 (n : Type*) [FT n] [DE n] : IK (UG n CC:Set (MX n n CC)):=by
 have l:IsClosed (UG n CC:Set (MX n n CC)):=by
  have:(UG n CC:Set (MX n n CC)) ={U:MX n n CC | U*Uᴴ=1∧Uᴴ*U=1}:=by
   ext U;exact⟨fun h=>⟨yU h,J1 h⟩,fun h=>U2 h.1⟩
  rw[this];exact(isClosed_eq (cI.mul cI.matrix_conjTranspose) cK).inter
   (isClosed_eq (cI.matrix_conjTranspose.mul cI) cK)
 refine Metric.isCompact_of_isClosed_isBounded l ?_
 rw[Metric.isBounded_iff_subset_closedBall 0];refine⟨(card n:RR),fun U hU => ?_⟩
 rw[mem_closedBall_zero_iff,Matrix.linfty_opNorm_def];have c:∀ i j:n,‖U i j‖≤1:=fun i j=>by
  have a:=cF (cF (yU hU) i) i;simp only[sT,mP3,cT,oE] at a;have q:=kA Complex.re a
  simp only[re_sum,Complex.one_re,rD,kJ,ofReal_re,nS] at q;have r : ‖U i j‖ ^ 2≤1:=by
   have hs : ‖U i j‖ ^ 2≤∑ k:n,‖U i k‖ ^ 2 :=sL3 (f:=fun k:n=>‖U i k‖ ^ 2)
     (fun _ _=>sq_nonneg _) (mU j)
   linarith
  nlinarith[nG (U i j)]
 have e:(uV.sup fun i:n=>∑ j:n,‖U i j‖₊)≤(card n:NNReal) :=Finset.sup_le fun i _=>by
   have:(∑ j:n,‖U i j‖ : RR)≤card n:=by
    calc
     ∑ j:n,‖U i j‖≤∑ _j:n,(1:RR):=Finset.sum_le_sum fun j _=>c i j
     _=card n:=by simp
   have o:(∑ j:n,(‖U i j‖₊ : RR))≤(card n:RR):=by simpa only[coe_nnnorm] using this
   exact_mod_cast o
 exact_mod_cast e
private def a4 {p} {d : Fin p → ℕ} (P : FS (FS (Fin p))) (a : P → Bool) :SG (MG (zA d) CC) :=
 Subgroup.closure {g | ∃(z:CC) (M:(B:P)→MX (zB d B.1) (zB d B.1) CC), ‖z‖=1∧(∀ B,M
 B∈zS d B.1 (a B))∧g.1=z•yP P M}
private lemma bA {p} {d : Fin p → ℕ} (l : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (r : zL (zH d) P)
 (a : P → Bool) (u : ∀ B : P, a B = true → ∀ i ∈ B.1, d i = 2) :
 (a4 (d:=d) P a:Set (MG (zA d) CC)) = {g | ∃(z:CC) (M:(B:P)→MX (zB d B.1) (zB d
  B.1) CC), ‖z‖=1 ∧ (∀ B:P,M B∈zS d B.1 (a B)) ∧
   g.1=z•yP P M}:=by
 let S:Set (MG (zA d) CC) :=
  {g | ∃(z:CC) (M:(B:P)→MX (zB d B.1) (zB d B.1) CC), ‖z‖=1 ∧ (∀ B:P,M B∈zS
   d B.1 (a B)) ∧ g.1=z•yP P M}
 have c:=fun B:P=>bd (d:=d) (B:=B.1) (b:=a B) (u B)
 have o:=r.2.1;have q:=au l r;let H:SG (MG (zA d) CC) :=
  {
   carrier:=S
   one_mem':=⟨1,fun _=>1,norm_one,fun B=>(c B).2.2.1,by rw[oS,bm l o q];rfl⟩
   mul_mem':=fun⟨C,M1,w,v,y⟩ ⟨z2,M2,hz2,hM2,e2⟩ =>
    ⟨C*z2,fun B=>M1 B*M2 B,by rw[norm_mul,w,hz2,xO],fun B=>(c B).2.2.2.1 (v B) (hM2 B),by
      rw[uW,y,e2,smul_mul_smul_comm,aZ l o q]⟩
   inv_mem':=fun{g} ⟨z,M,hz,hM,e⟩ =>
    ⟨star z,fun B=>(M B)ᴴ,by rw[norm_star,hz],fun B=>(c B).2.2.2.2 (hM B),by
      have A:g.1∈UG (zA d) CC:=e ▸aU hz (bz l o q fun B=>(c B).1 (hM B))
      rw[uI2 (J1 A),sT,e,jS,bn]⟩}
 change(Subgroup.closure S:Set (MG (zA d) CC)) =(H:Set (MG (zA d) CC))
 exact kA SetLike.coe (lT ((cL3 _).mpr fun _ h=>h) sC4)
private lemma dr {p} {d : Fin p → ℕ} (l : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (h : zL (zH d) P)
 (a : P → Bool) (u : ∀ B : P, a B = true → ∀ i ∈ B.1, d i = 2) :
 IK (a4 (d:=d) P a:Set (MG (zA d) CC)):=by
 rw[bA l h a u];have c:=fun B:P=>bd (d:=d) (B:=B.1) (b:=a B) (u B)
 have D:=h.2.1;have E:=au l h;let Kz:Set CC:=sphere 0 1
 let KM:Set ((B:P)→MX (zB d B.1) (zB d B.1) CC) :=
  Set.univ.pi fun B=>zS d B.1 (a B)
 have J:IK Kz:=isCompact_sphere 0 1
 have G:IK KM:=isCompact_univ_pi fun B =>(e6 _).of_isClosed_subset (c B).2.1 (c B).1
 let F:Kz×KM→MG (zA d) CC:=fun q =>
  ay (aU (mem_sphere_zero_iff_norm.mp q.1.2) (bz l D E fun B=>(c B).1 (q.2.2 B trivial)))
 have v:CN (fun M:(B:P)→MX (zB d B.1) (zB d B.1) CC => yP P M) :=cP fun x=>cP fun y =>
   fP _ fun B _ =>(continuous_apply_apply (fun i:B.1=>x i.1) (fun i:B.1=>y i.1)).comp (cY B)
 have r:CN (fun q:Kz×KM=>(F q).1) :=(cV.comp continuous_fst).smul (v.comp (cV.comp continuous_snd))
 have w:CN F:=Units.continuous_iff.mpr ⟨r,r.matrix_conjTranspose⟩
 have C:Set.range F ={g | ∃(z:CC) (M:(B:P)→MX (zB d B.1) (zB d B.1) CC),‖z‖=1 ∧(∀ B:P,M
  B∈zS d B.1 (a B)) ∧
   g.1=z•yP P M}:=by
  ext g;constructor
  · rintro⟨⟨⟨z,o⟩,⟨M,e⟩⟩,rfl⟩;exact⟨z,M,mem_sphere_zero_iff_norm.mp o,fun B=>e B trivial,rfl⟩
  · rintro⟨z,M,o,e,K⟩;exact⟨⟨⟨z,mem_sphere_zero_iff_norm.mpr o⟩,⟨M,fun B _=>e B⟩⟩,uX K.symm⟩
 have A:F '' (Set.univ:Set (Kz×KM))=Set.range F:=Set.image_univ;rw[←C,←A]
 have H:IK (Set.univ:Set (Kz×KM)) :=Set.univ_prod_univ▸(isCompact_iff_isCompact_univ.mp J).prod
   (isCompact_iff_isCompact_univ.mp G)
 exact H.image w
private lemma aW {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i) (mp : zN d) :
 (qQ mp:Set (MG (zA d) CC)) = {g | ∃(z:CC) (M:(B:mp.1)→MX (zB d
 B.1) (zB d B.1) CC), ‖z‖=1∧(∀ B,M B∈zS d B.1 (decide (B.1∈mp.3))) ∧
 g.1=z•yP mp.1 M} := bA a mp.2 _ fun B h=>(mp.5 B.1 (dT2 h)).2
private lemma e7 {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i) (mp : zN d) : IK
 (qQ mp:Set (MG (zA d) CC)) := dr a mp.2 _ fun B h=>(mp.5
 B.1 (dT2 h)).2
private def ds (n : Type*) [FT n] [DE n] :Set (MX n n CC) := {U | U∈UG n CC∧U.det=1}
private def e8 (n : Type*) [FT n] [DE n] :Set (MX n n CC) := {U | U∈UG n CC∧Uᵀ*U=1∧U.det=1}
private def aG (k : ℕ) :MX (Fin k×Fin 2) (Fin k×Fin 2) CC := fun p q => if p.1=q.1 then
   if p.2.1=0∧q.2.1=1 then 1 else if p.2.1=1∧q.2.1=0 then -1 else 0
  else 0
private def dt (k : ℕ) :Set (MX (Fin k×Fin 2) (Fin k×Fin 2) CC) := {U | U∈UG (Fin k×Fin 2) CC ∧
 Uᵀ*aG k*U=aG k}
private lemma e9 (n : Type*) [FT n] [DE n] : PC (ds n):=by
 refine⟨1,⟨qO _,dO⟩,fun U ⟨hUu,hUdet⟩ => ?_⟩
 by_cases be:Nonempty n
 · obtain⟨H⟩:=be;have b2:Uᴴ*U=1:=J1 hUu;have ad:U*Uᴴ=1:=yU hUu
   let u:Fin (card n+1)→CC:=fun k =>Complex.exp ((((k.1:RR)/(card n+1:RR):RR):CC)*I)
   have J k:‖u k‖=1:=nI _;have aa:fJ u:=fun j k h=>fX (by
    have F:(card n+1:RR)>0:=by positivity
    have hd : |(j.1:RR)/(card n+1:RR)-(k.1:RR)/(card n+1:RR)| < 1:=by
     rw[←sub_div,abs_div,abs_of_pos F,div_lt_one F]
     have:=j.2;have:=k.2
     exact abs_lt.mpr ⟨by
      exact_mod_cast(by
      omega : -((card n:ℤ)+1)<(j.1:ℤ)-k.1),by exact_mod_cast(by omega:(j.1:ℤ)-k.1<(card n:ℤ)+1)⟩
    obtain⟨m,d2⟩:=Complex.exp_eq_exp_iff_exists_int.mp h;have N:=kA Complex.im d2
    simp only[Complex.add_im,mul_im,Complex.I_re,Complex.I_im,xO,xZ2,dZ,zR,ofReal_im,ofReal_re] at N
    have bb:(m:CC).im=0∧(m:CC).re=(m:RR):=⟨Complex.intCast_im m,Complex.intCast_re m⟩
    have bt:(pi:CC).im=0∧(pi:CC).re=pi :=⟨ofReal_im _,ofReal_re _⟩
    simp only[mul_re,mul_im,Complex.I_re,Complex.I_im,bb.1,bb.2,bt.1,bt.2,Complex.re_ofNat,
     Complex.im_ofNat,xZ2,zX,dZ,bZ,xO] at N
    have eg:(2:RR) ≤ pi:=Real.two_le_pi;have Y:m=0:=by
     by_contra d3;have A:(1:RR)≤abs (m:RR):=by exact_mod_cast Int.one_le_abs d3
     have z:1*(2*pi)≤abs (m:RR)*(2*pi) :=mul_le_mul_of_nonneg_right A (by linarith)
     have h3:abs ((j.1:RR)/(card n+1)-(k.1:RR)/(card n+1)) =abs (m:RR)*(2*pi):=by
      rw[show (j.1:RR)/(card n+1)-(k.1:RR)/(card n+1) =
       (m:RR)*(2*pi) by linarith,abs_mul,abs_of_pos (show (0:RR)<2*pi by linarith)]
     linarith
    subst Y;simp only[Int.cast_zero,zX,dZ] at N;exact_mod_cast(div_left_inj' F.ne').mp N)
   obtain⟨k,hk⟩:∃ k,IsUnit (1+u k•U).det:=by
    by_contra aA;have cm:∀ k,∃ v:n→CC,v≠0∧(1+u k•U).mulVec v=0:=fun k=>by
     have d4 : ¬ IsUnit (1+u k•U).det:=fun h=>aA ⟨k,h⟩
     exact Matrix.exists_mulVec_eq_zero_iff.mpr (nN3 fun hn=>d4 (isUnit_iff_ne_zero.mpr hn))
    choose v eb hv using cm;have ba:∀ k,U*ᵥ(v k) = -(u k)⁻¹•v k:=fun k=>by
     have X:u k≠0:=fun q=>by simpa[q] using J k
     have Y:u k•U*ᵥ(v k) = -(v k):=nR (by simpa only[aV,oV,sV2] using hv k)
     simpa only[sS2,iV X,oS,gS,neg_smul] using kA ((u k)⁻¹ • ·) Y
    have a1:∀ j k,j≠k→star (v j)⬝ᵥv k=0:=fun j k cA=>by
     have A:star (U*ᵥ(v j))⬝ᵥU*ᵥ(v k)=star (v j)⬝ᵥv k:=by
      rw[Matrix.star_mulVec,dM2,Matrix.vecMul_vecMul,b2,Matrix.vecMul_one]
     rw[ba j,ba k,star_smul,smul_dotProduct,dS,qM,qM, ←aX,star_neg,neg_mul,mul_neg,gN] at A
     have c7:star (u j)*u j=1:=by rw[rD,jK,←ofReal_pow,J j,one_pow,ofReal_one]
     have e2:star (u j)⁻¹*(u k)⁻¹≠1:=fun e=>cA (aa (by
      have X:u k≠0:=fun q=>by simpa[q] using J k
      rwa [star_inv₀,←iL2 c7,inv_inv,mul_inv_eq_one₀ X] at e))
     exact(yM (show (star (u j)⁻¹*(u k)⁻¹-1)*(star (v j)⬝ᵥv k)=0 by
      linear_combination A)).resolve_left (sub_ne_zero.mpr e2)
    have d1:LinearIndependent CC v:=Fintype.linearIndependent_iff.mpr fun c hc j=>by
     have h:=kA (star (v j) ⬝ᵥ ·) hc;simp only[dotProduct_sum,dS,dotProduct_zero,qM] at h
     rw[sG j (fun k _ cB=>by rw[a1 j k cB.symm,xZ2]) (by simp)] at h
     have ef:star (v j)⬝ᵥv j≠0:=by
      obtain⟨i,hi⟩:=V1 (eb j);have dm:star (v j)⬝ᵥv j=((∑ r,normSq (v j r):RR):CC):=by
       rw[rU];refine sC rfl fun r _ => ?_
       rw[pI2,rD,Complex.normSq_eq_conj_mul_self]
      rw[dm];exact ofReal_ne_zero.mpr (lL (qP.mpr hi) (sL3 (f:=fun r=>normSq (v j r)) (fun _ _=>qN
       _) (mU i))).ne'
     exact rR3 (yM h) ef
    have d0:=d1.fintype_card_le_finrank;rw[Module.finrank_pi,kF] at d0;omega
   have b0:u k≠0:=fun q=>by simpa[q] using J k
   let W:MX n n CC:=u k•U;have an:W*Wᴴ=1:=by
    rw[show Wᴴ=star (u k)•Uᴴ from jS _ _,sX2,xS2,ad,sS2,rD,xC2 (u k),jK, ←ofReal_pow,J
     k,one_pow,ofReal_one,oS]
   have c5:Wᴴ*W=1:=mul_eq_one_comm.mp an;let Q:MX n n CC:=(1+W)⁻¹;have P:(1+W)*Q=1:=mJ _ hk
   have b1:Q*(1+W)=1:=jN _ hk;let K:MX n n CC:=(1-W)*Q;have y:(I•K).IsHermitian:=by
    change(I•K)ᴴ=I•K;rw[jS,rD,conj_I,neg_smul,←gS];refine kA (I • ·) ?_
    have c3:IsUnit (1+Wᴴ).det:=by rw[←jO,←jA,det_conjTranspose];exact hk.star
    have hq:(1+Wᴴ)*Qᴴ=1:=by simpa only[jM,jA,jO] using kA Matrix.conjTranspose b1
    have hc:(1+Wᴴ)*(1-W) = -((1-Wᴴ)*(1+W)):=by
     simp only[Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,oM2,mO,c5];abel
    have A:(1+Wᴴ)*Kᴴ=(1+Wᴴ)*(-K):=by
     dsimp only[K];rw[jM,jB,jO, ←mA,hq,oM2,mN2, ←mA (1+Wᴴ),hc,nM2,mA (1-Wᴴ),P,mO,gN]
    have z:=kA ((1+Wᴴ)⁻¹ * ·) A;rw[←mA,←mA,jN _ c3,oM2,oM2] at z;rw[z,gN]
   let V:MX n n CC:=y.eigenvectorUnitary.1;have G:Vᴴ*V=1:=J1 y.eigenvectorUnitary.2
   have C:V*Vᴴ=1:=yU y.eigenvectorUnitary.2
   have c2:K=V*diagonal (fun i => -I*(y.eigenvalues i:CC))*Vᴴ:=by
    have O:=kA ((-I) • ·) y.spectral_theorem
    change(-I)•(I•K) =(-I)•(V*diagonal (RCLike.ofReal∘y.eigenvalues)*Vᴴ) at O
    rw[sS2,show (-I)*I=1 by linear_combination -I_sq,oS,←sX2,←xS2] at O
    exact O.trans (kA (fun D=>V*D*Vᴴ) (by ext i j;by_cases h:i=j<;>simp[h]))
   have ac:1+K=(2:CC)•Q:=by
    have E:(1+W)+(1-W)=(2:CC)•(1:MX n n CC):=xE fun i j=>by simp only[aA2,bA3,sA3,qM];ring
    calc
     1+K=((1+W)+(1-W))*Q:=by rw[Matrix.add_mul,P]
     _=(2:CC)•Q:=by rw[E,sU,oM2]
   have ab:1-K=W*((2:CC)•Q):=by
    have E:(1+W)-(1-W)=(2:CC)•W:=xE fun i j=>by simp only[aA2,bA3,sA3,qM];ring
    calc
     1-K=((1+W)-(1-W))*Q:=by rw[Matrix.sub_mul,P]
     _=W*((2:CC)•Q):=by rw[E,sU,mS2]
   have cj:∀ i,(1:CC)-I*(y.eigenvalues i:CC)≠0:=fun i e=>by have:=kA Complex.re e;simp at this
   let M:n→CC:=fun i =>(1+I*(y.eigenvalues i:CC))*(1-I*(y.eigenvalues i:CC))⁻¹
   have c6:W=V*diagonal M*Vᴴ:=by
    have c0(f:n→CC):1+V*diagonal f*Vᴴ =V*diagonal (fun i=>1+f i)*Vᴴ:=by
     rw[show (1:MX n n CC)=V*1*Vᴴ by rw[mO,C],
      ←Matrix.add_mul,←Matrix.mul_add];exact kA (fun D=>V*D*Vᴴ) (by
       ext i j;by_cases h:i=j<;>simp[h])
    have F:(V*diagonal M*Vᴴ)*((2:CC)•Q)=W*((2:CC)•Q):=by
     rw[←ab,←ac,c2,c0,show (1:MX n n CC)-V*diagonal (fun i => -I*(y.eigenvalues i:CC))*Vᴴ =
       1+V*diagonal (fun i=>I*(y.eigenvalues i:CC))*Vᴴ by
       rw[bE2,←nM2,←mN2]
       exact kA (fun D=>1+V*D*Vᴴ) (by ext i j;by_cases h:i=j<;>simp[h]),
      c0]
     simp only[mA];rw[←mA Vᴴ V,G,oM2, ←mA (diagonal M),dG];refine kA (fun D=>V*(D*Vᴴ)) (by
      ext i j;by_cases h:i=j
      · subst h;simp only[dE,M];rw[show 1 + -I*(y.eigenvalues i:CC) =
         1-I*(y.eigenvalues i:CC) by ring,inv_mul_cancel_right₀ (cj i)]
      · simp[h])
    have e0:((2:CC)•Q)*((2:CC)⁻¹•(1+W))=1:=by rw[sX2,xS2,sS2,b1];norm_num
    have z:=kA (· * ((2:CC)⁻¹•(1+W))) F
    rw[mA _ ((2:CC)•Q),mA W ((2:CC)•Q),e0,mO,mO] at z;exact z.symm
   let w:n→CC:=fun i=>(u k)⁻¹*M i
   have c4:U=V*diagonal w*Vᴴ:=by
    have:U=(u k)⁻¹•W:=by dsimp only[W];rw[sS2,iV b0,oS]
    rw[this,c6,←sX2,←xS2]
    exact kA (fun D=>V*D*Vᴴ) (by ext i j;by_cases h:i=j<;>simp[w,h])
   have Z:Vᴴ*U*V=diagonal w:=by rw[c4];simp only[mA];rw[G,mO,←mA Vᴴ V,G,oM2]
   have aB i:‖w i‖=1:=by
    have A:(diagonal w)ᴴ*diagonal w=1:=by
     rw[←Z];simp only[jM,jJ,mA];rw[←mA V,C,oM2, ←mA Uᴴ,b2,oM2,G]
    have z:=cF (cF A i) i;have h3:(‖w i‖ ^ 2:RR)=1:=ofReal_eq_one.mp (by
     simpa only[cD2,Pi.star_def,dG,dE,oE,rD,jK,nS,ofReal_pow] using z)
    nlinarith[nG (w i)]
   have a2:∏ i,w i=1:=(by rw[←dD,←Z,dM,dM,hUdet,xO, ←dM,G,dO]);let l:n→RR:=fun i=>arg (w i)
   have hexpθ:∀ i,Complex.exp ((l i:CC)*I)=w i:=fun i=>by simpa[l,aB i] using nA (w i)
   obtain⟨m,F⟩:=Complex.exp_eq_one_iff.mp (show Complex.exp ((∑ i,(l i:CC))*I)=1 by
     rw[uF,exp_sum];exact(pC rfl fun i _=>hexpθ i).trans a2)
   have ea:∑ i,l i=(m:RR)*(2*pi):=by
    have A:∑ i,(l i:CC)=(m:CC)*(2*(pi:CC)) :=rX iZ (by linear_combination F);have z:=kA Complex.re A
    rw[←rU] at z;simpa[ofReal_re] using z
   let o:n→RR:=fun i=>if i=H then l i-(m:RR)*(2*pi) else l i
   have hφ0:∑ i,o i=0:=by
    rw[←aQ _ _ (mU H)];have E:∑ i∈uV.erase H,o i=∑ i∈uV.erase H,l i :=sC rfl fun i hi=>iN (nM hi)
    have O:=(aQ uV l (mU H)).symm;simp only[o,↓reduceIte,E];linarith
   have hexpφ:∀ i,Complex.exp ((o i:CC)*I)=w i:=fun i=>by
    by_cases h:i=H
    · subst h;simp only[o,↓reduceIte,Complex.ofReal_sub,bX,Complex.exp_sub,hexpθ]
      rw[show (((m:RR)*(2*pi):RR):CC)*I =(m:ℤ)*(2*pi*I) by push_cast;ring,
       Complex.exp_int_mul_two_pi_mul_I,div_one]
    · simp only[o,iN h,hexpθ]
   let a:RR→MX n n CC:=fun t =>V*diagonal (fun i=>Complex.exp (((t*o i:RR):CC)*I))*Vᴴ
   have hγc:CN a :=(cK.matrix_mul (cP fun i=>cP fun j=>by
     by_cases h:i=j
     · subst h;simp only[dE];exact continuous_exp.comp ((rC.comp (cI.mul cK)).mul cK)
     · simpa[diagonal_apply_ne _ h] using cK)).matrix_mul cK
   refine⟨{
    toFun:=fun t=>a (t:RR)
    continuous_toFun:=hγc.comp cV
    source':=by simp[a,C]
    target':=by simp only[Set.Icc.coe_one,a,oX,hexpφ,←Z,mA];rw[C,mO,←mA,C,oM2]},
    fun t=>⟨J2 ?_,?_⟩⟩
   · rw[sT];set D:MX n n CC:=diagonal fun i=>Complex.exp ((((t:RR)*o i:RR):CC)*I)
     change(V*D*Vᴴ)ᴴ*(V*D*Vᴴ)=1;simp only[jM,jJ,mA]
     have c1:Dᴴ=diagonal fun i=>star (Complex.exp ((((t:RR)*o i:RR):CC)*I)) :=cD2 _
     rw[c1];rw[←mA Vᴴ,G,oM2, ←mA (diagonal _),dG];have cf:(diagonal fun i =>
      star (Complex.exp ((((t:RR)*o i:RR):CC)*I)) *Complex.exp ((((t:RR)*o i:RR):CC)*I))=1:=by
      ext i j;by_cases h:i=j
      · subst h;rw[dE,oE,rD,jK]
        have hn : ‖Complex.exp ((((t:RR)*o i:RR):CC)*I)‖=1:=by simpa[aX] using nI ((t:RR)*o i)
        rw[hn];norm_num
      · simp[diagonal_apply_ne _ h,oN h]
     rw[cf,oM2,C]
   · change(V*diagonal _*Vᴴ).det=1;rw[dM,dM,dD,←exp_sum,mul_right_comm,←dM,C,dO,oX]
     have e1:∑ i,(((t:RR)*o i:RR):CC)*I=0:=by
      rw[←uF,show ∑ i,(((t:RR)*o i:RR):CC) =
       ((t:RR):CC)*((∑ i,o i:RR):CC) by push_cast;rw[←fU],hφ0];simp
     rw[e1,cX0]
 · have E:U=1:=xE fun i=>fE (be ⟨i⟩)
   subst E;exact JoinedIn.refl ⟨qO _,dO⟩
private lemma cp {n : Type*} [FT n] [DE n] {J : MX n n CC} (a2 : IsUnit J.det) {U : MX n n CC}
 (aB : U ∈ UG n CC) (aA : Uᵀ * J * U = J)
 (Z : ∀ v : n → CC, (1 + U).mulVec v = 0 → v = 0) :
 JI {W:MX n n CC | W∈UG n CC∧Wᵀ*J*W=J∧W.det=1} 1 U:=by
 have y:U*Uᴴ=1:=yU aB;have H:IsUnit (1+U).det:=(Matrix.isUnit_iff_isUnit_det _).mp
  (Matrix.mulVec_injective_iff_isUnit.mp fun a b h =>
   yZ3 (Z (a-b) (by rw[mulVec_sub,h,bS2])))
 let Q:MX n n CC:=(1+U)⁻¹;have o:(1+U)*Q=1:=mJ _ H;have e:Q*(1+U)=1:=jN _ H;let A:MX n n CC:=(1-U)*Q
 have ac:A=Q*(1-U):=by
  have b1:(1+U)*(1-U)=(1-U)*(1+U):=by simp only[xD2,dX,xB,bX,mO,oM2];abel
  calc
   (1-U)*Q=Q*((1+U)*(1-U))*Q:=by
    rw[←mA,e,oM2]
   _=Q*(1-U)*((1+U)*Q):=by rw[b1];simp only[mA]
   _=Q*(1-U):=by rw[o,mO]
 have q:Aᴴ = -A:=by
  have ad:(1+Uᴴ)*Qᴴ=1:=by simpa[Matrix.conjTranspose_add] using kA Matrix.conjTranspose e
  have u:(1+U)*Aᴴ = -(1-U):=by
   have hu:1+U=U*(1+Uᴴ):=by simp[mul_add,y,add_comm]
   calc
    (1+U)*Aᴴ = U*((1+Uᴴ)*Qᴴ)*(1-Uᴴ):=by
     rw[hu];simp[A,conjTranspose_mul,mA]
    _=U-1:=by rw[ad,mO,xB,mO,y]
    _ = -(1-U):=by abel
  rw[show Aᴴ=Q*((1+U)*Aᴴ) by
   rw[←mA,e,oM2],u,mN2,←ac]
 have a1:Aᵀ*J+J*A=0:=by
  have e1:(1+Uᵀ)*Aᵀ=1-Uᵀ:=by
   have:A*(1+U)=1-U:=by dsimp only[A];rw[mA,e,mO]
   simpa only[tM,tD,transpose_sub,tO] using kA Matrix.transpose this
  have e0:(1+Uᵀ)*(Aᵀ*J+J*A)*(1+U)=0:=by
   calc
    (1+Uᵀ)*(Aᵀ*J+J*A)*(1+U) = ((1+Uᵀ)*Aᵀ)*J*(1+U) +(1+Uᵀ)*J*((1-U)*(Q*(1+U))):=by
     dsimp only[A,Q];simp only[mA,Matrix.mul_add,Matrix.add_mul,tM];abel
    _=(1-Uᵀ)*J*(1+U)+(1+Uᵀ)*J*(1-U):=by rw[e1,e,mO]
    _=J+J-(Uᵀ*J*U+Uᵀ*J*U):=by simp only[xD2,dX,xB,bX,mO,oM2,mA];abel
    _=0:=by rw[aA,bS2]
  have K:(1+Uᵀ)*((Aᵀ*J+J*A)*((1+U)*Q))=0:=by simpa only[mA,zM] using kA (· * Q) e0
  rw[o,mO] at K;have an:Qᵀ*(1+Uᵀ)=1:=by simpa only[tM,tD,tO] using kA Matrix.transpose o
  simpa only[←mA,an,oM2,mZ] using kA (Qᵀ * ·) K
 have r(t:RR):IsUnit (1+(t:CC)•A).det:=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp fun a b b0=>by
   set v:=a-b;have F:star v⬝ᵥ(1+(t:CC)•A).mulVec v=0:=by rw[mulVec_sub,b0,bS2,dotProduct_zero]
   simp only[aV,oV,sV2,dotProduct_add,dS,qM] at F;set z:CC:=star v⬝ᵥA*ᵥv;have ba:star z = -z:=by
    simp only[z,dotProduct,mulVec,star_sum,sM3,fU,←Finset.sum_neg_distrib]
    rw[sC3];refine sC rfl fun i _ =>sC rfl fun j _ => ?_
    have:star (A j i) = -A i j:=cF (cF q i) j
    simp only[pI2,star_star,this];ring
   have bb:z.re=0:=by
    have:=kA Complex.re ba
    simp only[rD,conj_re,neg_re] at this;linarith
   have G:=kA Complex.re
    F;simp only[add_re,mul_re,ofReal_re,ofReal_im,bb,xZ2,zX,bZ,dZ,Complex.zero_re] at G
   have b2:∑ i,normSq (v i)=0:=by
    rw[←G];simp only[dotProduct,pI2,re_sum];exact sC rfl fun i _=>by rw[rD,xC2,kJ,ofReal_re]
   exact yZ3 (funext fun i=>Complex.normSq_eq_zero.mp (lT ((sL3 (fun j _=>qN (v j)) (mU i)).trans
    b2.le) (qN
    (v i)))))
 let P:RR→MX n n CC:=fun t=>1+(t:CC)•A
 let N:RR→MX n n CC:=fun t=>1-(t:CC)•A
 let c:RR→MX n n CC:=fun t=>N t*(P t)⁻¹
 have E:CN P:=cK.add ((rC.comp cI).smul cK);have aa:CN N:=cK.sub ((rC.comp cI).smul cK)
 have hγc:CN c:=by
  rw[show c=fun t=>N t*((P t).det⁻¹•(P t).adjugate) from
   funext fun t=>by dsimp only[c];rw[Matrix.inv_def,Ring.inverse_eq_inv']]
  exact aa.matrix_mul ((E.matrix_det.inv₀ fun t=>(r t).ne_zero).smul E.matrix_adjugate)
 have hγ1:c 1=U:=by
  have u:(N 1-U*P 1)*(1+U)=0:=by
   calc
    (N 1-U*P 1)*(1+U) = (1-U)*(1+U)-(1-U)*(Q*(1+U))-U*(1+U)-U*((1-U)*(Q*(1+U)))+U*(1+U):=by
     dsimp only[N,P,A];rw[ofReal_one,oS];simp only[xD2,dX,xB,bX,mO,oM2,mA];abel
    _=0:=by rw[e,mO];simp only[xD2,xB,bX,mO,oM2];abel
  have h2:N 1=U*P 1:=yZ3 (by simpa[mA,o] using kA (· * Q) u)
  rw[show c 1=N 1*(P 1)⁻¹ from rfl,h2,mA,mJ _ (r 1),mO]
 refine⟨{
  toFun:=fun t=>c (t:RR)
  continuous_toFun:=hγc.comp cV
  source':=by simp[c,N,P]
  target':=hγ1},fun t => ?_⟩
 set s:RR:=(t:RR);have l:P s*(P s)⁻¹=1:=mJ _ (r s);have D:P s*N s=N s*P s:=by
  ext i j;simp only[P,N,mP3,aA2,bA3,sA3,qM,dX,xD2,bX,xB,sD,sF2];simp[mA2];ring
 have V:(P s)ᴴ=N s:=by simp[P,N,conjTranspose_smul,q,bE2]
 have M:(N s)ᴴ=P s:=(by simp[P,N,conjTranspose_smul,q,bE2]);have w:Aᵀ*J = -(J*A):=nL a1
 have C:(N s)ᵀ*J=J*P s:=by
  simp only[N,P,transpose_sub,tO,tS,bX,xD2,oM2,mO,sU,mS2,w,gS,sub_neg_eq_add]
 have ab:(P s)ᵀ*J=J*N s:=by simp only[N,P,tD,tO,tS,dX,oM2,mO,sU,mS2,w,gS,bE2,xD2,mul_neg,mO]
 have X:((P s)⁻¹)ᵀ*(P s)ᵀ=1:=(by simpa only[←tM,tO] using kA Matrix.transpose l);refine⟨J2 ?_,?_,?_⟩
 · have O:((P s)⁻¹)ᴴ*N s=1:=by
    rw[←V,←jM,l,jO]
   simp only[c,sT];change(N s*(P s)⁻¹)ᴴ*(N s*(P s)⁻¹)=1
   rw[jM,M,mA,←mA (P s) (N s),D,mA (N s),l,mO,O]
 · calc
    (c s)ᵀ*J*c s = ((P s)⁻¹)ᵀ*((N s)ᵀ*J)*N s*(P s)⁻¹:=by
     simp[c,mA]
    _=((P s)⁻¹)ᵀ*(J*(P s*N s))*(P s)⁻¹:=by rw[C];simp[mA]
    _=((P s)⁻¹)ᵀ*(J*N s):=by rw[D];simp only[mA,l,mO]
    _=J:=by rw[←ab,←mA,X,oM2]
 · have Y:(N s).det=(P s).det:=rX a2.ne_zero (by
    rw[←det_transpose (N s),←dM,C,dM,xC2])
   change(N s*(P s)⁻¹).det=1;rw[dM,Y, ←dM,l,dO]
private lemma a5 {n : Type*} [FT n] (a b c e : n → CC) :
 vecMulVec a b*vecMulVec c e=(b⬝ᵥc)•vecMulVec a e:=by
 ext i j;simp[mP3,vA,dotProduct,fU,uF,aX,mul_left_comm]
private lemma cq {n : Type*} [FT n] (a b v : n → CC) :
 (vecMulVec a b).mulVec v=(b⬝ᵥv)•a:=funext fun i=>by
 simp only[mulVec,dotProduct,vA,Pi.smul_apply,qM,uF];exact sC rfl fun j _=>by ring
private lemma du {c n : Type*} [TopologicalSpace c] [PreconnectedSpace c]
 [FT n] [DE n] {f : c → MX n n CC} (e : CN f) {a₀ : c}
 (l : (f a₀).det = 1) (i : ∀ a, (f a).det ^ 2 = 1) (a : c) :(f a).det=1 :=
 isPreconnected_univ.subset_isClopen ⟨isClosed_eq e.matrix_det cK,
  (Set.ext fun s=>⟨fun h:(f s).det=1=>show (f s).det ≠ -1 by rw[h];norm_num,
   (sq_eq_one_iff.mp (i s)).resolve_right⟩)▸isOpen_ne_fun e.matrix_det cK⟩
  ⟨a₀,trivial,l⟩ trivial
private lemma dv {n : Type*} [FT n] {v : n → CC} (c : v ≠ 0) :
 ∃ s:RR,s≠0∧star ((s:CC)⁻¹•v)⬝ᵥ((s:CC)⁻¹•v)=1:=by
 have a:0<∑ i,normSq (v i):=by
  obtain⟨i,h⟩:=V1 c;exact lL (qP.mpr h) (sL3 (fun _ _=>qN _) (mU i))
 refine⟨sqrt (∑ i,normSq (v i)),(Real.sqrt_pos.mpr a).ne',?_⟩
 have e:star ((sqrt (∑ i,normSq (v i)):CC)⁻¹•v) ⬝ᵥ ((sqrt (∑ i,normSq (v i)):CC)⁻¹•v) =(((sqrt (∑
  i,normSq (v i)):CC)^2)⁻¹) *
   ((∑ i,normSq (v i):RR):CC):=by
  simp only[dotProduct,pI2,Pi.smul_apply,sM3,rD,Complex.conj_inv,jR,qM,rU,fU]
  exact sC rfl fun i _=>by rw[mul_mul_mul_comm,xC2 ((starRingEnd CC) _),kJ,←sq,inv_pow]
 rw[e,←ofReal_pow,sq_sqrt a.le,iV (ofReal_ne_zero.mpr a.ne')]
private lemma dx {n : Type*} [FT n] [DE n]
 {S : Set (MX n n CC)} (a : 1 ∈ S) (ab : ∀ U ∈ S, U ∈ UG n CC)
 (H : ∀ {A B}, A ∈ S → B ∈ S → A * B ∈ S)
 (h0 : ∀ U ∈ S, (∀ v, (1 + U).mulVec v = 0 → v = 0) → JI S 1 U)
 (O : ∀ U ∈ S, (∃ v : n → CC, v ≠ 0 ∧ (1 + U).mulVec v = 0) → ∃ (u w : n → CC) (R : RR → MX n n CC),
  star u ⬝ᵥ u = 1 ∧ star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧ U *ᵥ u = -u ∧ U *ᵥ w = -w ∧ CN R ∧ (∀ t, R t
  ∈ S) ∧ R 0 = 1 ∧ R 1 = 1 - (2 : CC) • (vecMulVec u (star u) + vecMulVec w (star w))) :
 PC S:=by
 suffices ∀ m,∀ U∈S,finrank CC (ker (toLin' (1+U)))=m → JI S 1 U from ⟨1,a,fun U hU=>this _ U hU
  rfl⟩
 intro m;induction m using Nat.strong_induction_on with | h m ih =>
 intro U hU hm;by_cases G:m=0
 · exact h0 U hU fun v C =>(sB CC).mp ((Submodule.finrank_eq_zero.mp (hm.trans G))▸C)
 · obtain⟨v,C,an⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (p:=ker (toLin' (1+U))) fun h =>
     G (hm.symm.trans (by rw[h];exact finrank_bot CC _))
   obtain⟨u,w,R,e,J,q,o,Z,Y,D,X,l⟩:=O U hU ⟨v,an,C⟩
   have r:star w⬝ᵥu=0:=by simpa[dotProduct,sC rfl fun _ _=>mul_comm _ _] using kA star q
   let P:=vecMulVec u (star u)+vecMulVec w (star w)
   have c y:P*ᵥy=(star u⬝ᵥy)•u+(star w⬝ᵥy)•w:=by simp[P,aV,cq]
   have V:R 1*R 1=1:=by
    have W:P*P=P:=by simp only[P,Matrix.add_mul,Matrix.mul_add,a5,e,J,q,r,oS,zS2,dZ,zR]
    calc
     R 1*R 1=(1-(2:CC)•P)*(1-(2:CC)•P):=by rw[l]
     _=1-(2:CC)•P-((2:CC)•P-((2:CC)*(2:CC))•(P*P)):=by
      rw[Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,oM2,mO,mS2,oM2,sU,mS2,sS2]
     _=1:=by rw[W];ext i j;simp only[bA3,sA3,qM];ring
   have a2:ker (toLin' (1+R 1*U)) ≤
    ker (toLin' (1+U)):=fun x hx=>by
    have a:(R 1).mulVec (U*ᵥx) = -x :=nR (by simpa[aV] using hx);rw[l,bV2,oV,sV2,c] at a
    have F:∀{z},U*ᵥz = -z→star z⬝ᵥP.mulVec (U*ᵥx) =star z⬝ᵥU*ᵥx→star z⬝ᵥU*ᵥx=0:=fun{z} hz hp=>by
     have a1:Uᴴ*ᵥz = -z:=neg_eq_iff_eq_neg.mp (by
      simpa[mulVec_neg,vV,show Uᴴ*U=1 from J1 (ab U hU)] using (kA Uᴴ.mulVec hz).symm)
     have M:star z⬝ᵥU*ᵥx = -(star z⬝ᵥx):=by
      rw[dM2,←show star (Uᴴ*ᵥz)=star z ᵥ*U by
       simpa only[jJ] using Matrix.star_mulVec Uᴴ z,a1,star_neg,neg_dotProduct]
     have K:=kA (star z ⬝ᵥ ·) a;rw[dotProduct_sub,dS,←c,hp,dotProduct_neg,qM,M] at K
     rw[M];exact neg_eq_zero.mpr ((yM (by
      linear_combination K:(2:CC)*(star z⬝ᵥx)=0)).resolve_left tZ)
    rw[F o (by simp[c,dotProduct_add,e,q]),F Z (by simp[c,dotProduct_add,J,r])] at a
    simp only[zS2,dZ,sZ4,bZ] at a;change(1+U).mulVec x=0;simp[aV,a]
   have aa:finrank CC (ker (toLin' (1+R 1*U)))<m:=by
    rw[←hm];refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne a2 fun he => ?_)
    have ad:u∈ker (toLin' (1+U)):=by change(1+U).mulVec u=0;simp[aV,o]
    have N:(1+R 1*U).mulVec u=0 :=show u∈ker (toLin' (1+R 1*U)) from he▸ad
    rw[aV,oV,←vV,o,mulVec_neg,l,bV2,oV,sV2,c,e,r,oS,zS2,dZ] at N;have ac:u=0:=funext fun i=>(yM (by
     have:=cF N i
     simp only[Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,qM,Pi.zero_apply] at this
     linear_combination this:(2:CC)*u i=0)).resolve_left tZ
    simp[ac] at e
   let U':=R 1*U;have E:U'∈S:=H (D 1) hU
   exact(ih _ aa U' E rfl).trans ⟨⟨⟨fun t=>R t*U',(Y.comp cV).matrix_mul cK⟩,by
    simp[X],by simp[U',←mA,V]⟩,fun t=>H (D t) E⟩
private lemma fa (n : Type*) [FT n] [DE n] : PC (e8 n):=by
 have X:IsUnit (1:MX n n CC).det:=by simp
 have M:∀{W:MX n n CC},W∈UG n CC → Wᵀ*W=1→∀ i j,star (W i j)=W i j:=fun{W} hWu hWt i j=>by
  have h3:Wᴴ=Wᵀ:=by rw[←mO Wᴴ,←mul_eq_one_comm.mp hWt,←mA,show Wᴴ*W=1 from J1 hWu,oM2]
  simpa[conjTranspose_apply,tA] using cF (cF h3 j) i
 have aA:∀{W:MX n n CC},(∀ i j,star (W i j)=W i j) →(∃ v:n→CC,v≠0∧(1+W).mulVec v=0) →
  ∃ u:n→CC,star u=u∧u⬝ᵥu=1∧W*ᵥu = -u:=fun{W} hWr ⟨v,hvn,hv0⟩=>by
  have E:W*ᵥv = -v:=nR (by simpa[aV] using hv0);have Y:W*ᵥ(star v) = -star v:=funext fun i=>by
   simpa[mulVec,dotProduct,hWr i] using kA star (cF E i)
  obtain⟨a,c5,c6,c4⟩:∃ a:n→CC,a≠0∧star a=a∧W*ᵥa = -a:=by
   by_cases hp:v+star v≠0
   · exact⟨v+star v,hp,by simp[add_comm],by rw[Matrix.mulVec_add,E,Y,gD]⟩
   · refine⟨I•(v-star v),fun h0=>hvn (funext fun i => ?_),
      funext fun i=>by simp[RCLike.star_def];ring,
      by rw[Matrix.mulVec_smul,mulVec_sub,E,Y,←gS];congr 1;abel⟩
     have a1:=cF (nN3 hp) i;have a2:=cF (rL3 (smul_eq_zero.mp h0) iZ) i;exact(yM (by
      simp only[Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at a1 a2
      linear_combination a1+a2:(2:CC)*v i=0)).resolve_left tZ
  obtain⟨s,_,H⟩:=dv c5;have aB:star ((s:CC)⁻¹•a)=(s:CC)⁻¹•a:=funext fun i=>by
   simp[star_inv₀,RCLike.star_def,show (starRingEnd CC) (a i)=a i from cF c6 i]
  exact⟨(s:CC)⁻¹•a,aB,by rwa [aB] at H,by rw[Matrix.mulVec_smul,c4,gS]⟩
 refine dx ⟨qO _,by simp,dO⟩ (fun _ h=>h.1) (fun{A B} hA hB=>⟨mM _ hA.1 hB.1,by
   rw[tM,mA,←mA Aᵀ,hA.2.1,oM2,hB.2.1],by rw[dM,hA.2.2,hB.2.2,xO]⟩)
  (fun U hU hk=>by
   obtain⟨c,hγ⟩:=cp X hU.1 (by simp[hU.2.1]) hk
   exact⟨c,fun t=>⟨(hγ t).1,by simpa using (hγ t).2.1,(hγ t).2.2⟩⟩)
  fun U hU hex => ?_
 obtain⟨u,r,e,V⟩:=aA (M hU.1 hU.2.1) hex;have F:∀ k,(starRingEnd CC) (u k)=u k:=fun k=>cF r k
 let R1:MX n n CC:=1-(2:CC)•vecMulVec u u
 have ac:R1ᵀ=R1:=by ext i j;simp[R1,mA2,eq_comm,vA,mul_comm]
 have aa:R1ᴴ=R1:=by ext i j;simp[R1,mA2,eq_comm,vA,F,mul_comm]
 have C:R1*R1=1:=by simp only[R1,bX,xB,oM2,mO,sU,mS2,a5,e,oS];ext i j;simp only[bA3,sA3,qM];ring
 have ab:R1.det = -1:=by
  rw[show R1=1+Matrix.replicateCol (Fin 1) ((-2:CC)•u) *Matrix.replicateRow (Fin 1) u by
   ext i j;simp[R1,mP3,vA,bE2,aX],
   Matrix.det_one_add_mul_comm,Matrix.det_unique]
  have H:∑ x,u x*(2*u x)=2:=by
   rw[show (fun x=>u x*(2*u x))=fun x=>2*(u x*u x) from funext fun _=>by ring,
    ←fU,show ∑ x,u x*u x=1 from e,xO]
  simp[mP3,H];norm_num
 have O:R1*U∈UG n CC:=mM _ (J2 (by rw[sT,aa,C])) hU.1
 have N:(R1*U)ᵀ*(R1*U)=1:=by rw[tM,ac,mA,←mA R1,C,oM2,hU.2.1]
 obtain⟨w,G,z,P⟩:=aA (M O N) (bK fun an=>by
  obtain⟨c,hγ⟩:=cp X O (by rw[xO];exact N) fun b hb =>bK fun c7=>an ⟨b,c7,hb⟩
  have Z:(R1*U).det=1:=by simpa[c.target] using (hγ ⟨1,by norm_num⟩).2.2
  rw[dM,ab,hU.2.2] at Z;norm_num at Z)
 have b0 k:(starRingEnd CC) (w k)=w k:=cF G k;have l:u⬝ᵥw=0:=by
  have h1:u⬝ᵥR1.mulVec (U*ᵥw) = -(u⬝ᵥw):=by rw[vV,P,dotProduct_neg]
  simp only[R1,bV2,oV,sV2,cq,dotProduct_sub,dS,e,qM,xO] at h1
  have c3:Uᵀ.mulVec u = -u:=neg_eq_iff_eq_neg.mp (by
   simpa[vV,hU.2.1,mulVec_neg] using (kA Uᵀ.mulVec V).symm)
  have h2:u⬝ᵥU*ᵥw = -(u⬝ᵥw):=by rw[dM2,←Matrix.mulVec_transpose,c3,neg_dotProduct]
  exact(yM (by linear_combination h1+h2:(2:CC)*(u⬝ᵥw)=0)).resolve_left tZ
 have y:w⬝ᵥu=0:=by rwa [dotProduct_comm]
 have ad:U*ᵥw = -w:=by
  have:=kA R1.mulVec P
  rw[mulVec_neg,vV,←mA,C,oM2] at this;simpa[R1,bV2,sV2,cq,l] using this
 let S:MX n n CC:=vecMulVec u u+vecMulVec w w;let K:MX n n CC:=vecMulVec w u-vecMulVec u w
 let R:RR→MX n n CC:=fun t =>1+((Real.cos (pi*t)-1:RR):CC)•S+((Real.sin (pi*t):RR):CC)•K
 have J s t:R s*R t=R (s+t):=by
  have c0:S*S=S:=by simp[S,add_mul,mul_add,a5,e,z,l,y]
  have b1:K*K = -S:=by simp only[K,S,bX,xB,a5,e,z,l,y,oS,zS2];abel
  have bt:S*K=K:=by simp only[S,K,dX,xB,a5,e,z,l,y,oS,zS2];abel
  have b2:K*S=K:=by simp only[S,K,bX,xD2,a5,e,z,l,y,oS,zS2];abel
  simp only[R,xD2 pi s t,Real.cos_add,Real.sin_add,dX,xD2,oM2,mO,sU,mS2,c0,b1,bt,b2,gS]
  ext i j;push_cast;simp only[aA2,nA2,sA3,qM];ring
 have o:R 0=1:=by simp[R]
 have D s:R s∈UG n CC∧(R s)ᵀ*R s=1:=by
  have c2:Sᵀ=S:=by ext i j;simp[S,vA,mul_comm]
  have bb:Kᵀ = -K:=by ext i j;simp[K,vA,mul_comm]
  have be:(R s)ᵀ=R (-s):=by simp[R,c2,bb,mul_neg]
  have q:(R s)ᴴ=R (-s):=by
   have c1:Sᴴ=S:=by ext i j;simp[S,vA,F,b0,mul_comm]
   have ba:Kᴴ = -K:=by ext i j;simp[K,vA,F,b0,mul_comm]
   dsimp only[R];rw[jA,jA,jO,jS,jS,rD,jR,jR,c1,ba,mul_neg,Real.cos_neg,Real.sin_neg,
    Complex.ofReal_neg,neg_smul,gS]
  exact⟨J2 (by rw[sT,q,J,neg_add_cancel,o]),by rw[be,J,neg_add_cancel,o]⟩
 have q:CN R:=by
  have hc:CN fun t:RR=>pi*t:=cK.mul cI
  exact(cK.add ((rC.comp ((Real.continuous_cos.comp hc).sub cK)).smul cK)).add
   ((rC.comp (Real.continuous_sin.comp hc)).smul cK)
 refine⟨u,w,R,by rwa [r],by rwa [G],by rwa [r],V,ad,q,fun t=>⟨(D t).1,(D t).2,du q (by rw[o,dO])
   (fun s=>by simpa[sq,dM,det_transpose] using kA Matrix.det (D s).2) t⟩,o,?_⟩
 rw[r,G];simp only[R,xO,Real.cos_pi,Real.sin_pi];ext i j;push_cast;simp[S];ring
private lemma dy (k : ℕ) :aG k*aG k = -1 := xE fun⟨i,a⟩ ⟨j,b⟩=>by
  simp only[mP3,uT,fU2,aG,nA2,mA2,Prod.ext_iff]
  by_cases c:i=j<;>fin_cases a<;>fin_cases b<;>simp[c,eq_comm]
private lemma dz (k : ℕ) :PC (dt k):=by
 let J:=aG k;have z:Jᵀ = -J:=xE fun⟨i,a⟩ ⟨j,b⟩=>by
  by_cases h:i=j<;>fin_cases a<;>fin_cases b<;>simp[J,aG,h,eq_comm]
 have aa:Jᴴ = -J:=xE fun⟨i,a⟩ ⟨j,b⟩=>by
  by_cases h:i=j<;>fin_cases a<;>fin_cases b<;>simp[J,aG,h,eq_comm]
 have y x:star (J*ᵥx)=J*ᵥ(star x):=funext fun⟨i,a⟩=>by
  simp only[pI2,mulVec,dotProduct,star_sum,sM3];exact sC rfl fun⟨j,b⟩ _=>by
   by_cases h:i=j<;>fin_cases a<;>fin_cases b<;>simp[J,aG,h]
 have q:J*J = -1:=dy k
 have ab:IsUnit J.det:=isUnit_iff_exists_inv.mpr ⟨(-J).det,by rw[←dM,mN2,q,gN,dO]⟩
 refine dx ⟨qO _,by simp⟩ (fun _ h=>h.1) (fun{A B} hA hB=>⟨mM _ hA.1 hB.1,by
   calc
    (A*B)ᵀ*J*(A*B) = Bᵀ*(Aᵀ*J*A)*B:=by
     simp only[tM,mA]
    _=J:=by rw[hA.2,hB.2]⟩)
  (fun U hU hk=>by
   obtain⟨c,hγ⟩:=cp ab hU.1 hU.2 hk;exact⟨c,fun t=>⟨(hγ t).1,(hγ t).2.1⟩⟩)
  fun U hU ⟨v,hvn,hv⟩ => ?_
 obtain⟨s,_,M⟩:=dv hvn;let u:=(s:CC)⁻¹•v
 have F:U*ᵥu = -u:=(by simp[u,Matrix.mulVec_smul,nR (by simpa[aV] using hv)]);let w:=J*ᵥ(star u)
 have W:U*ᵥw = -w:=by
  have ac:U.map star*Uᵀ=1:=by
   simpa only[sT,tM,tO,show Uᴴᵀ=U.map star from rfl] using kA Matrix.transpose (yU hU.1)
  have a2:J*U=U.map star*J:=by
   have l:U.map star*Uᵀ*J*U=U.map star*J:=by simpa only[mA] using kA (U.map star * ·) hU.2
   rwa [ac,oM2] at l
  have h:=kA (fun x=>star (J*ᵥx)) F
  rw[mulVec_neg,star_neg,vV,a2,←vV] at h
  have l:star ((U.map star).mulVec (J*ᵥu))=U*ᵥw:=funext fun i=>by
   change star (∑ r,star (U i r)*(J*ᵥu) r)=∑ r,U i r*w r;rw[star_sum];refine sC rfl fun r _ => ?_
   rw[sM3,star_star];exact kA (U i r * ·) (cF (y u) r)
  rwa [l,y u] at h
 have N:star w⬝ᵥw=1:=by
  rw[show star w=u ᵥ*Jᴴ by simpa using Matrix.star_mulVec J (star u),aa]
  dsimp only[w]
  rwa [dM2,Matrix.vecMul_vecMul,nM2,q,gN,Matrix.vecMul_one,dotProduct_comm]
 have C:star u⬝ᵥw=0:=(yM (by
  have l:star u⬝ᵥJ*ᵥ(star u) = -(star u⬝ᵥJ*ᵥ(star u)):=by
   conv_lhs=>rw[dM2,←Matrix.mulVec_transpose,z,Matrix.neg_mulVec,neg_dotProduct,dotProduct_comm]
  linear_combination l:(2:CC)*(star u⬝ᵥw)=0)).resolve_left tZ
 have aA:star w⬝ᵥu=0:=by simpa[dotProduct,sC rfl fun _ _=>mul_comm _ _] using kA star C
 let Pu:=vecMulVec u (star u);let Pw:=vecMulVec w (star w);have E:Puᵀ*J=J*Pw:=xE fun i j=>by
  simp only[Pu,Pw,mP3,tA,vA,pI2];have o:∑ r,u r*J r j = -star (w j):=by
   rw[show star (w j)=(J*ᵥu) j by simpa[w] using cF (y (star u)) j,
    show -(J*ᵥu) j=(Jᵀ.mulVec u) j by rw[z,Matrix.neg_mulVec];rfl]
   simp only[mulVec,dotProduct];exact sC rfl fun _ _=>xC2 _ _
  have D:∑ r,J i r*w r = -star (u i):=by
   change(J.mulVec (J*ᵥ(star u))) i=_;rw[vV,q,Matrix.neg_mulVec,oV];rfl
  calc
   ∑ r,u r*star (u i)*J r j=star (u i)*∑ r,u r*J r j:=by
    rw[fU];exact sC rfl fun _ _=>by ring
   _=(∑ r,J i r*w r)*star (w j):=by rw[o,D];ring
   _=∑ r,J i r*(w r*star (w j)):=by rw[uF];exact sC rfl fun _ _=>by ring
 have P:Pwᵀ*J=J*Pu:=by
  have h:=kA Matrix.transpose E;simp only[tM,Matrix.transpose_transpose,z,mN2,nM2] at h;exact
   neg_inj.mp
   h.symm
 let e:RR→CC:=fun t=>Complex.exp (((pi*t:RR):CC)*I)
 have K t:e (-t)*e t=1:=by
  simp only[e,←eP];push_cast;rw[show (pi:CC) * -(t:CC)*I+(pi:CC)*(t:CC)*I=0 by ring,cX0]
 have ad t:star (e t)=e (-t):=by simp[e,←Complex.exp_conj,RCLike.star_def,mul_neg]
 let R:RR→MX (Fin k×Fin 2) (Fin k×Fin 2) CC:=fun t =>1+(e t-1)•Pu+(e (-t)-1)•Pw
 have H:CN e:=continuous_exp.comp ((rC.comp (cK.mul cI)).mul cK)
 refine⟨u,w,R,M,N,C,F,W,(cK.add ((H.sub cK).smul cK)).add (((H.comp continuous_neg).sub cK).smul
  cK),fun t => ?_,by simp[R,e],?_⟩
 · have G:R (-t)*R t=1:=by
    have X:Pu*Pu=Pu:=by dsimp only[Pu];rw[a5,M,oS]
    have a1:Pw*Pw=Pw:=by dsimp only[Pw];rw[a5,N,oS]
    have Y:Pu*Pw=0:=by dsimp only[Pu,Pw];rw[a5,C,zS2]
    have Z:Pw*Pu=0:=by dsimp only[Pu,Pw];rw[a5,aA,zS2]
    dsimp only[R];rw[gN];simp only[Matrix.add_mul,Matrix.mul_add,oM2,mO,sU,mS2,X,a1,Y,Z,sZ4,dZ]
    ext i j;simp only[aA2,sA3,qM];linear_combination (K t)*(Pu i j+Pw i j)
   have O:Puᴴ=Pu:=xE fun i j=>by simp only[cT,Pu,vA,pI2,sM3,star_star];ring
   have V:Pwᴴ=Pw:=xE fun i j=>by simp only[cT,Pw,vA,pI2,sM3,star_star];ring
   refine⟨J2 ?_,?_⟩
   · have hc:(R t)ᴴ=R (-t):=by
      simp[R,conjTranspose_smul,O,V,ad]
     rw[sT,hc,G]
   · have an:(R t)ᵀ*J=J*R (-t):=by
      simp only[R,gN,tD,tS,tO,dX,xD2,oM2,mO,sU,mS2,E,P];abel
     change(R t)ᵀ*J*R t=J;rw[an,mA,G,mO]
 · have o:e 1 = -1:=by simp[e,Complex.exp_pi_mul_I]
   have D:e (-1) = -1:=by have:=K 1;rw[o] at this;linear_combination -this
   simp only[R,o,D,Pu,Pw];ext i j;simp only[aA2,bA3,sA3,qM];ring
private lemma fc {k : ℕ} {U : MX (Fin k × Fin 2) (Fin k × Fin 2) CC} (i : U ∈ dt k) :U.det=1:=by
 have a:(aG k).det≠0:=fun h=>by
  have:=kA Matrix.det (dy k)
  rw[dM,h,zX,Matrix.det_neg,dO] at this;norm_num[Fintype.card_prod] at this
 obtain⟨c,hγ⟩:=(dz k).joinedIn 1 ⟨qO _,by simp⟩ U i
 have e:=du c.continuous (a₀:=(0:unitInterval)) (by simp[c.source]) (fun t=>rX a (by
   have:=kA Matrix.det (hγ t).2
   rw[dM,dM,det_transpose] at this;linear_combination this)) (1:unitInterval)
 rwa [c.target] at e
private noncomputable def aD :MX (Fin 2×Fin 2) (Fin 2×Fin 2) CC := ((sqrt 2:CC)⁻¹)•of fun p q =>
 match p.1.1,p.2.1,q.1.1,q.2.1 with
  | 0,0,0,0=>1
  | 0,0,1,1=>I
  | 0,1,0,1=>I
  | 0,1,1,0=>1
  | 1,0,0,1=>I
  | 1,0,1,0 => -1
  | 1,1,0,0=>1
  | 1,1,1,1 => -I
  | _,_,_,_=>0
private lemma fd : aD∈UG (Fin 2×Fin 2) CC ∧ aDᵀ * (of fun p q:Fin 2×Fin 2 => (if p.1.1=0∧q.1.1=1
 then (1:CC) else if p.1.1=1∧q.1.1=0 then -1 else 0) * (if p.2.1=0∧q.2.1=1 then (1:CC) else if
 p.2.1=1∧q.2.1=0 then -1 else 0)) *
   aD=1:=by
 set s:=(sqrt 2:CC)⁻¹;have e:(s*s)•(2:CC)•(1:MX (Fin 2×Fin 2) (Fin 2×Fin 2) CC)=1:=by
  rw[sS2,←mul_inv,←ofReal_mul,Real.mul_self_sqrt (by norm_num)];norm_num
 have h:star s=s:=(by simp[s,RCLike.star_def]);refine⟨J2 ?_,?_⟩
 · rw[sT,aD,jS,h,sX2,xS2,sS2,←e];refine kA ((s*s) • ·) (xE fun⟨a,c⟩ ⟨b1,b2⟩ => ?_)
   simp only[mP3,cT,fA,sA3,qM,uT,fU2,mA2,Prod.ext_iff]
   fin_cases a<;>fin_cases c<;>fin_cases b1<;>fin_cases b2 <;> simp[RCLike.star_def,mul_comm
    I]<;>norm_num
 · rw[aD,tS,sX2,sX2,xS2,sS2,←e];refine kA ((s*s) • ·) (xE fun⟨a,c⟩ ⟨b1,b2⟩ => ?_)
   simp only[mP3,tA,fA,sA3,qM,uT,fU2,mA2,Prod.ext_iff]
   fin_cases a<;>fin_cases c<;>fin_cases b1<;>fin_cases b2<;>simp<;>norm_num
private lemma cr {p} {d : Fin p → ℕ} {B : FS (Fin p)} (w : ∀ i ∈ B, d i = 2) (J : Even #B) : ∃ W:MX
 (zB d B) (zB d B) CC, W∈UG (zB d B) CC ∧ Wᵀ*zP d B*W=1:=by
 rcases J with ⟨r,hr⟩
 have H : #B=2*r:=(by omega);let c:Fin (2*r)≃B:=(B.orderIsoOfFin H).toEquiv
 let l:zB d B→Fin r→Fin 2×Fin 2:=fun u t =>
  (fG (w _ (c ⟨2*t.1,by
   omega⟩).2) (u (c ⟨2*t.1,by
   omega⟩)), fG (w _ (c ⟨2*t.1+1,by omega⟩).2) (u (c ⟨2*t.1+1,by omega⟩)))
 let a:zB d B≃(Fin r→Fin 2×Fin 2) :=
  {
   toFun:=l
   invFun:=fun f i =>
    let k:=c.symm i;let t:Fin r:=⟨k.1/2,by omega⟩
    fG (w i.1 i.2).symm (if k.1 % 2=0 then (f t).1 else (f t).2)
   left_inv:=fun u=>funext fun i=>fX (by
    have Y:∀(j:B),j=i→(u j).1=(u i).1:=by rintro _ rfl;rfl
    have Z:∀ m (hm:m<2*r),m=(c.symm i).1 → c ⟨m,hm⟩=i :=fun _ _ e=>(kA c (fX e)).trans (aS c i)
    dsimp only[l];split_ifs with hm<;>exact Y _ (Z _ _ (by omega)))
   right_inv:=fun f=>funext fun t=>pE2 (fX (by
     dsimp only[l];simp only[sA c,Nat.mul_mod_right,↓reduceIte]
     exact kA (fun s:Fin r=>(f s).1.1) (fX (by dsimp;omega))))
    (fX (by
     dsimp only[l];simp only[sA c,show (2*t.1+1) % 2≠0 by omega,↓reduceIte]
     exact kA (fun s:Fin r=>(f s).2.1) (fX (by dsimp;omega))))}
 obtain⟨N,K⟩:=fd;let J22:MX (Fin 2×Fin 2) (Fin 2×Fin 2) CC:=fun p q =>
  (if p.1.1=0∧q.1.1=1 then (1:CC) else if p.1.1=1∧q.1.1=0 then -1 else 0) *
  (if p.2.1=0∧q.2.1=1 then (1:CC) else if p.2.1=1∧q.2.1=0 then -1 else 0)
 have E(u v:zB d B):zP d B u v=∏ t:Fin r,J22 (a u t) (a v t):=by
  simp only[zP];rw[←c.prod_comp];have F:∀ m:ℕ,∀ f:Fin (2*m)→CC,(∏ k:Fin (2*m),f k) =
    ∏ t:Fin m,f ⟨2*t.1,by omega⟩*f ⟨2*t.1+1,by omega⟩:=by
   intro m;induction m with
   | zero=>intro _;simp
   | succ m ihm =>
    intro f;have D:2*(m+1)=2*m+1+1:=(by ring);let g:Fin (2*m+1+1)→CC:=f∘fG D.symm
    have:(∏ k:Fin (2*(m+1)),f k)=∏ k:Fin (2*m+1+1),g k :=Fintype.prod_equiv (fG D) _ _ fun _=>rfl
    rw[this,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc,ihm,Fin.prod_univ_castSucc]
    simp only[g,comp_apply,fG2,Fin.val_castSucc,Fin.val_last,aX];rfl
  rw[F];rfl
 let W:MX (zB d B) (zB d B) CC:=fun u v =>∏ t:Fin r,aD (a u t) (a v t)
 have o(A C:MX (Fin 2×Fin 2) (Fin 2×Fin 2) CC) (u v:zB d B):((of fun x y=>∏ t:Fin r,A (a x t)
  (a y t)) *(of fun x y=>∏ t:Fin r,C (a x t) (a y t))) u v =∏ t:Fin r,(A*C) (a u t) (a v t):=by
  simp only[mP3,fA,←pM];rw[←a.symm.sum_comp];simp_rw[aS a]
  exact(pS fun t k=>A (a u t) k*C k (a v t)).symm
 refine⟨W,J2 ?_,?_⟩
 · ext u v;have P:Wᴴ=of fun x y =>
    ∏ t:Fin r,aDᴴ (a x t) (a y t):=by
    ext x y;change star (∏ t,aD (a y t) (a x t))=_;rw[star_prod];rfl
   have M:aDᴴ*aD=1:=by rw[←sT];exact J1 N
   change(Wᴴ*of fun x y=>∏ t,aD (a x t) (a y t)) u v=_
   rw[P,o,M];by_cases h:u=v
   · subst h;simp only[oE,Finset.prod_const_one]
   · rw[oN h];obtain⟨t,z⟩:=V1 (fun he:a u=a v=>h (a.injective he))
     exact pY (mU t) (oN z)
 · ext u v;have X:Wᵀ=of fun x y =>
    ∏ t:Fin r,aDᵀ (a x t) (a y t):=by
    ext x y;rfl
   have O:zP d B=of fun x y=>∏ t:Fin r,J22 (a x t) (a y t) :=xE E
   change(Wᵀ*zP d B *of fun x y=>∏ t,aD (a x t) (a y t)) u v=_
   have U:(of fun x y=>∏ t,aDᵀ (a x t) (a y t)) *(of fun x y=>∏ t,J22 (a x t) (a y t)) =of fun x
    y=>∏ t,(aDᵀ*J22) (a x t) (a y t) :=xE (o aDᵀ J22)
   have V:(of fun x y=>∏ t,(aDᵀ*J22) (a x t) (a y t)) *(of fun x y=>∏ t,aD (a x t) (a y t)) =of fun
    x y=>∏ t,(aDᵀ*J22*aD) (a x t) (a y t):=xE (o _ _)
   change((Wᵀ*zP d B)*of fun x y =>
    ∏ t,aD (a x t) (a y t)) u v=_
   rw[X,O,U,V];have G:aDᵀ*J22*aD=1:=K;rw[G];by_cases h:u=v
   · subst h;simp
   · rw[oN h];obtain⟨t,z⟩:=V1 (fun he:a u=a v=>h (a.injective he))
     exact pY (mU t) (oN z)
private lemma dB {p} {d : Fin p → ℕ} {B : FS (Fin p)} (D : ∀ i ∈ B, d i = 2) (N : Odd #B) :
 ∃(e:zB d B≃Fin (2^(#B-1))×Fin 2)
  (W:MX (zB d B) (zB d B) CC),
  W∈UG (zB d B) CC ∧
  reindex e e (Wᵀ*zP d B*W)=aG (2^(#B-1)):=by
 obtain⟨k,P⟩:=N;obtain⟨w,z⟩:=yC2 (show 0<#B by omega)
 let B':=B.erase w;have G:Even #B':=⟨k,by rw[cD z,P];omega⟩
 obtain⟨W',M,K⟩:=cr (d:=d) (B:=B') (fun i A=>D i (oM A)) G
 let l:zB d B≃zB d B'×Fin 2 :=
  ⟨fun u=>(fun i=>u ⟨i.1,oM i.2⟩,fG (D w z) (u ⟨w,z⟩)),fun q i=>if h:i.1=w then fG (by
   rw[h,D w z]) q.2 else q.1 ⟨i.1,wE ⟨h,i.2⟩⟩,
   fun u=>funext fun⟨i,A⟩=>by
    by_cases h:i=w;· subst h;dsimp only;simp
    · simp[h],
   fun⟨v,a⟩=>pE2 (funext fun i=>by simp[nM i.2]) (by simp)⟩
 have O:card (zB d B')=2^(#B-1):=by
  simp only[card_pi,kF,pK2];rw[pC rfl fun i A=>D i (oM A),pR,cD z]
 let o:zB d B'≃Fin (2^(#B-1)):=Fintype.equivOfCardEq (by simp[O])
 let W:MX (zB d B) (zB d B) CC:=of fun u v =>
  if (l u).2=(l v).2 then W' (l u).1 (l v).1 else 0
 refine⟨l.trans (o.prodCongr (Equiv.refl _)),W,J2 ?_,?_⟩
 · ext u v;simp only[W,mP3,sT,cT,fA,←l.symm.sum_comp,uT,aS,mA2,←l.injective.eq_iff,Prod.ext_iff]
   by_cases E:(l u).2=(l v).2
   · have J:W'ᴴ*W'=1:=J1 M
     have:=cF (cF J (l u).1) (l v).1
     simpa[E,mP3,mA2] using this
   · refine(sZ fun x _=>sZ fun c _ => ?_).trans (by simp[E])
     by_cases F:c=(l u).2;· subst F;simp[E]
     · simp[F]
 · have H u v:zP d B u v=zP d B' (l u).1 (l v).1 *(if (l u).2=0∧(l v).2=1 then 1
    else if (l u).2=1∧(l v).2=0 then -1 else 0):=by
     simp only[zP];rw[←mQ _ _ (mU (⟨w,z⟩:B)),xC2];congr 1
     · exact(prod_bij (fun(i:B') _=>(⟨i.1,oM i.2⟩:B)) (fun i _=>wE ⟨fun e=>nM i.2 (kA Subtype.val
        e),mU
        _⟩) (fun _ _ _ _ e=>sX (kA (fun x:B=>x.1) e)) (fun i A=>⟨⟨i.1,wE ⟨fun e=>nM A (sX
        e),i.2⟩⟩,mU _,rfl⟩) (fun _ _=>rfl)).symm
     · simp only[l,Equiv.coe_fn_mk,fX2,fG2,Fin.val_cast,Fin.val_zero,Fin.val_one]
   ext ⟨r,a⟩ ⟨s,b⟩
   simp only[rA,bA2,symm_trans_apply,Equiv.prodCongr_symm,Equiv.refl_symm,Equiv.prodCongr_apply,mP3,
    tA,W,fA,H,
    ←l.symm.sum_comp,uT,aS,aG]
   let C (u v:Fin 2):CC:=if u=0∧v=1 then 1 else if u=1∧v=0 then -1 else 0
   refine(sC rfl fun y _=>(sG b (fun c _ h=>by simp[h]) (by simp)).trans
    (show _=(W'ᵀ*zP d B') (o.symm r) y*W' y (o.symm s)*C a b by
     simp only[Prod.map_apply,Equiv.refl_apply,↓reduceIte]
     change(∑ x,∑ t:Fin 2,(if t=a then W' x (o.symm r) else 0) *(zP d B' x y*C t b))*W' y
      (o.symm s)=_
     rw[show ∑ x,∑ t:Fin 2,(if t=a then W' x (o.symm r) else 0) *(zP d B' x y*C t b) =
      (W'ᵀ*zP d B') (o.symm r) y*C a b by
      rw[mP3,uF];refine sC rfl fun x _ => ?_
      rw[sG a (fun t _ h=>by simp[h]) (by simp),iP rfl,tA,aX]];ring)).trans ?_
   rw[←uF,←mP3,K];by_cases h:r=s
   · subst h;rw[oE,oX];fin_cases a<;>fin_cases b<;>simp[C]
   · rw[oN (o.symm.injective.ne h),zX];simp[h]
private lemma fe {p} {d : Fin p → ℕ} {B : FS (Fin p)} {b : Bool} (X : b = true → ∀ i ∈ B, d i = 2) :
 PC (zS d B b) ∧
  ∀ U∈zS d B b,U.det=1:=by
 cases b with
 | false =>simp only[zS,bF2,↓reduceIte];exact⟨e9 (zB d B),fun _ h=>h.2⟩
 | true =>
  have D:=X rfl;have F:∀{m:Type} [FT m] [DE m] (e:zB d B≃m)
   (W:MX (zB d B) (zB d B) CC) (K:MX m m CC) (reqDet:Bool),
   W∈UG (zB d B) CC →
   reindex e e (Wᵀ*zP d B*W)=K →
   PC {S:MX m m CC | S∈UG m CC ∧Sᵀ*K*S=K∧(reqDet=true→S.det=1)} →
   (∀ S:MX m m CC,S∈UG m CC→Sᵀ*K*S=K → (reqDet=true→S.det=1)→S.det=1) →
   PC {U∈zQ d B | reqDet=true→U.det=1} ∧∀ U∈{U∈zQ d B |
    reqDet=true→U.det=1},U.det=1 :=
   fun{m} _ _ e W K reqDet hWu hWJ hKpc hKdet=>by
    have J:Wᴴ*W=1:=J1 hWu;have r:W*Wᴴ=1:=yU hWu;have G:Wᴴᵀ*Wᵀ=1:=by rw[←tM,r,tO]
    have z:Wᴴ.det*W.det=1:=by rw[←dM,J,dO]
    have u:∀{a c:Type} [FT a] [FT c] [DE a] [DE c] (f:a ≃ c) (A C:MX a a CC),reindex f f
     (A*C)=reindex f f A*reindex f f C :=
     fun f A C=>xE fun _ _=>by simp[mP3,←f.sum_comp]
    have H:Wᴴ∈UG (zB d B) CC :=U2 (by simpa[sT] using J)
    have M:∀{U},U∈zQ d B→(reqDet=true→U.det=1) → let S:=reindex e e (Wᴴ*U*W)
     S∈UG m CC∧Sᵀ*K*S=K∧(reqDet=true→S.det=1) :=
     fun{U} ⟨hUu,hUJ⟩ hUd=>by
      have O:=mM _ (mM _ H hUu) hWu;refine⟨U2 (by
       change reindex e e (Wᴴ*U*W) *reindex e e (Wᴴ*U*W)ᴴ=1
       rw[←u e,show _*(Wᴴ*U*W)ᴴ=1 from yU O];ext;simp[mA2]),
       by
        change reindex e e (_)ᵀ*K*_=K;rw[←hWJ,←u e,←u e];refine kA (reindex e e) ?_
        simp only[tM,mA]
        rw[←mA Wᴴᵀ Wᵀ,G,oM2, ←mA W Wᴴ,r,oM2, ←mA (zP d B) U W, ←mA Uᵀ (zP d B*U) W,
         ←mA Uᵀ (zP d B) U,hUJ],
       fun E=>by rw[dR,dM,dM,hUd E,xO,z]⟩
    let o:MX m m CC→MX (zB d B) (zB d B) CC :=
     fun S=>W*reindex e.symm e.symm S*Wᴴ
    have V:∀{S},S∈UG m CC→Sᵀ*K*S=K →(reqDet=true→S.det=1) → o S∈zQ d
     B∧(reqDet=true→(o S).det=1) :=fun{S} hSu hSJ hSd=>⟨⟨mM _ (mM _ hWu (U2 (by
       change _*reindex e.symm e.symm Sᴴ=1;rw[←u e.symm,show S*Sᴴ=1 from yU hSu]
       ext;simp[mA2]))) H,by
      have N:(reindex e.symm e.symm S)ᵀ*(Wᵀ*zP d B*W) *
       reindex e.symm e.symm S=Wᵀ*zP d B*W:=by
       rw[show Wᵀ*zP d B*W=reindex e.symm e.symm K by
        rw[←hWJ];ext;simp]
       change reindex e.symm e.symm Sᵀ*_*_=_;rw[←u e.symm,←u e.symm,hSJ]
      calc
       (o S)ᵀ*zP d B*o S = Wᴴᵀ*((reindex e.symm e.symm S)ᵀ *
        (Wᵀ*zP d B*W)*reindex e.symm e.symm S)*Wᴴ:=by
        simp[o,mA]
       _=zP d B:=by rw[N];simp only[mA];rw[r,mO,←mA,G,oM2]⟩,
      fun E=>by simp only[o,dM,dR,hSd E,xO];rw[xC2,z]⟩
    refine⟨⟨1,⟨(bY D).1,fun _=>dO⟩,fun{U} hU => ?_⟩,fun U hU=>by
      obtain⟨Y,Z,s3⟩:=M hU.1 hU.2;have q:=hKdet _ Y Z s3;simp only[dR,dM] at q
      rwa [aX,xC2 U.det,←aX,z,oX] at q⟩
    obtain⟨l,hγ⟩:=hKpc.joinedIn 1 ⟨qO _,by simp,fun _=>dO⟩
     _ (M hU.1 hU.2)
    have P:CN o:=(cK.matrix_mul (cP fun i =>
     cP fun j=>(cY (e j)).comp (cY (e i)))).matrix_mul cK
    exact⟨⟨⟨fun t=>o (l t),P.comp l.continuous⟩,by
      change o (l 0)=1;rw[l.source];have q:reindex e.symm e.symm (1:MX m m CC)=1:=by ext;simp[mA2]
      dsimp only[o];rw[q,mO,r],
     by
      change o (l 1)=U;rw[l.target]
      have q:reindex e.symm e.symm (reindex e e (Wᴴ*U*W)) =Wᴴ*U*W:=by ext;simp
      dsimp only[o];rw[q];simp only[mA];rw[r,mO,←mA W,r,oM2]⟩,
     fun t=>V (hγ t).1 (hγ t).2.1 (hγ t).2.2⟩
  by_cases y:Odd #B
  · obtain⟨e,W,hWu,hWJ⟩:=dB D y;obtain⟨w,v⟩:=F e W (aG (2^(#B-1))) false hWu hWJ
     (by simp only[bF2,IsEmpty.forall_iff,and_true];exact dz _)
     (fun S q h2 _=>fc ⟨q,h2⟩)
    simp only[bF2,IsEmpty.forall_iff,and_true] at w v
    simp only[zS,↓reduceIte,y];exact⟨w,v⟩
  · obtain⟨W,hWu,hWJ⟩:=cr D (not_odd_iff_even.mp y)
    obtain⟨w,v⟩:=F (Equiv.refl _) W 1 true hWu (xE fun i j=>cF (cF hWJ i) j)
     (by simp only[forall_const,mO];exact fa _)
     (fun _ _ _ h=>h rfl)
    simp only[forall_const] at w v;simp only[zS,↓reduceIte,y];exact⟨w,v⟩
private lemma dC {p} {d : Fin p → ℕ}
 (E : ∀ i, 1 ≤ d i) {P : FS (FS (Fin p))} (H : zL (zH d) P)
 (C : P → Bool) (J : ∀ B : P, C B = true → ∀ i ∈ B.1, d i = 2) :
 PC (a4 (d:=d) P C:Set (MG (zA d) CC)) ∧zG d (a4 (d:=d) P C):=by
 have aa:=H.2.1;have aB:=au E H;have c2:=fun B:P=>bd (d:=d) (B:=B.1) (b:=C B) (J B)
 have cA:=fun B:P=>(fe (d:=d) (B:=B.1) (b:=C B) (J B)).1
 have b0:PC (a4 (d:=d) P C:Set (MG (zA d) CC)):=by
  refine⟨1,(a4 (d:=d) P C).one_mem,fun{g} hg => ?_⟩
  have c3:g∈(a4 (d:=d) P C :
   Set (MG (zA d) CC)):=hg
  rw[bA E H C J] at c3;obtain⟨z,M,hz,hM,bb⟩:=c3;let o:RR:=z.arg;have b1:Complex.exp ((o:CC)*I)=z:=by
   have:=nA z
   rwa [hz,ofReal_one,oX] at this
  choose γB hγB using fun B:P=>(cA B).joinedIn 1 (c2 B).2.2.1 (M B) (hM B)
  let γval:unitInterval→MX (zA d) (zA d) CC:=fun t =>
   Complex.exp (((t.1*o:RR):CC)*I)•yP P fun B=>γB B t
  have hγu:∀ t,γval t∈UG (zA d) CC:=fun t =>aU (nI _) (bz E aa aB fun B=>(c2 B).1 (hγB B t))
  have hγc:CN γval :=(continuous_exp.comp ((rC.comp (cV.mul cK)).mul cK)).smul (cP fun x=>cP fun y
   =>
     fP _ fun B _ =>
      (continuous_apply_apply (fun i:B.1=>x i.1) (fun i:B.1=>y i.1)).comp (γB B).continuous)
  let l:Path (1:MG (zA d) CC) g :=
   {
    toContinuousMap:=⟨fun t=>ay (hγu t), Units.continuous_iff.mpr ⟨hγc,hγc.matrix_conjTranspose⟩⟩
    source':=uX (by simp[ay,γval,bm E aa aB])
    target':=uX (by simp[ay,γval,b1,bb])}
  refine⟨l,fun t => ?_⟩
  rw[bA E H C J];exact⟨_,_,nI _,fun B=>hγB B t,rfl⟩
 have cm:zF d≤a4 (d:=d) P C:=by
  rintro g ⟨U,hU,bb⟩;have aA:∀ i:Fin p,∃(w:CC) (V:MX (Fin (d i)) (Fin (d i)) CC),
   ‖w‖=1∧V∈UG (Fin (d i)) CC∧V.det=1∧U i=w•V:=fun i=>by
   have cf:0<d i:=E i;have ab : ‖(U i).det‖=1:=by
    have:=kA Matrix.det (J1 (hU i))
    rw[dM,sT,det_conjTranspose,dO,rD,xC2,kJ,nS] at this;have cB:=kA Complex.re this
    simp only[ofReal_re,Complex.one_re] at cB;nlinarith[nG (U i).det]
   let r:RR:=(U i).det.arg/(d i:RR);let w:CC:=Complex.exp ((r:CC)*I);have O : ‖w‖=1:=nI r
   have ac:w^d i=(U i).det:=by
    rw[←Complex.exp_nat_mul]
    have:(d i:CC)*((r:CC)*I)=((U i).det.arg:CC)*I:=by
     have:(d i:CC)≠0:=Z2 cf.ne'
     simp only[r,Complex.ofReal_div,Complex.ofReal_natCast];field_simp
    rw[this];simpa[ab] using nA (U i).det
   let V:=star w•U i;have c5:w*star w=1:=by simp[RCLike.star_def,kJ,nS,O]
   refine⟨w,V,O,aU (by rw[norm_star,O]) (hU i),?_,by dsimp only[V];rw[sS2,c5,oS]⟩
   simp only[V,det_smul,kF,←ac,←mul_pow,xC2 (star w) w,c5,one_pow]
  choose w V O c6 ba b2 using aA;change _∈(a4 (d:=d) P C:Set (MG (zA d) CC));rw[bA E H C J]
  let A:∀(B:P),((i:B.1)→MX (Fin (d i.1)) (Fin (d i.1)) CC) →
   MX (zB d B.1) (zB d B.1) CC :=
   fun _ F=>of fun u v=>∏ i,F i (u i) (v i)
  have X:∀ B F G,A B F*A B G=A B fun i=>F i*G i:=fun _ F G =>
   xE fun u v=>by
    simp only[A,mP3,fA,←pM];exact(pS fun(i:_) (k:Fin (d i.1))=>F i (u i) k*G i k (v i)).symm
  have an:∀ B,A B (fun _=>1)=1:=fun _=>xE fun u v=>by
   by_cases h:u=v;· subst h;simp[A]
   obtain⟨i,hi⟩:=V1 h;simp only[A,fA,oN h];exact pY (mU i) (oN hi)
  refine⟨∏ i,w i,fun B=>A B fun i=>V i.1,by simp[norm_prod,O],fun B => ?_,?_⟩
  · have c1:A B (fun i=>V i.1)∈UG (zB d B.1) CC :=J2 (by
      rw[sT,show (A B fun i=>V i.1)ᴴ =A B fun i=>(V i.1)ᴴ from xE fun _ _=>by
        simp[A,conjTranspose_apply],
       X,show (fun i:B.1=>(V i.1)ᴴ*V i.1)=fun _=>1 from funext fun i=>J1 (c6 i.1),an])
    have c0:(A B fun i=>V i.1).det=1:=by
     suffices ∀ s:FS B.1,(A B fun i=>if i∈s then V i.1 else 1).det=1 by simpa using this uV
     intro s;refine Finset.induction_on s (by simp[an]) fun i s cj ih => ?_
     rw[show (A B fun j=>if j∈insert i s then V j.1 else 1) =A B (fun j=>if j=i then V j.1 else 1)*A
      B (fun j=>if j∈s then V j.1 else 1) by rw[X];congr 1;funext j;by_cases h:j=i<;>simp[h,cj],
      dM,ih,xO]
     let e:zB d B.1≃Fin (d i.1)×(∀ j : {j:B.1 // j≠i},Fin (d j.1.1)) :=
      ⟨fun u=>(u i,fun j=>u j.1),fun q j=>if h:j=i then h▸q.1 else q.2 ⟨j,h⟩,fun u=>funext fun j=>by
        by_cases h:j=i;· subst h;exact dP rfl
        · exact dN h,
       fun⟨_,_⟩=>pE2 (dP rfl) (funext fun j=>dN j.2)⟩
     rw[←dR e,show reindex e e _ =Matrix.blockDiagonal (fun _=>V i.1) from xE fun⟨a1,r1⟩ ⟨a2,r2⟩=>by
      simp only[rA,bA2,Matrix.blockDiagonal_apply,A,fA];rw[←mQ _ _ (mU i)];by_cases hr:r1=r2
      · subst hr;simp only[e,Equiv.coe_fn_symm_mk,↓reduceIte,↓reduceDIte];rw[pO fun j hj=>by
         have c4:=nM hj;simp only[iN c4,dN c4,oE],xO]
      · obtain⟨j,hj⟩:=V1 hr;rw[iN hr];exact mP2 _ (pY (wE ⟨j.2,mU j.1⟩) (by simp[e,j.2,hj])),
      Matrix.det_blockDiagonal,pR,ba i.1,one_pow]
    have ad:C B=true→A B (fun i=>V i.1)∈zQ d B.1 :=fun N=>⟨c1,by
      let Jf:(i:B.1)→MX (Fin (d i.1)) (Fin (d i.1)) CC:=fun _=>of fun a b =>
       if a.1=0∧b.1=1 then 1 else if a.1=1∧b.1=0 then -1 else 0
      change(A B _)ᵀ*A B Jf*A B _=A B Jf
      rw[show (A B fun i=>V i.1)ᵀ=A B fun i=>(V i.1)ᵀ from rfl,X,X];congr 1;funext i
      let D:Fin 2≃Fin (d i.1):=fG (J B N i.1 i.2).symm
      have be:V i.1 (D 0) (D 0)*V i.1 (D 1) (D 1) - V i.1 (D 0) (D 1)*V i.1 (D 1) (D 0)=1:=by
       have c7:=(dR D.symm (V i.1)).trans (ba i.1)
       rwa [Matrix.det_fin_two] at c7
      ext a b;rw[←aS D a,←aS D b]
      simp only[mP3,tA,Jf,fA,←D.sum_comp,fU2,show ∀ c:Fin 2,(D c).1=c.1 from fun _=>rfl]
      generalize D.symm a=a';generalize D.symm b=b';have Y:∀ c:Fin 2,c.1=0 → c=0:=fun _ h=>fX h
      have Z:∀ c:Fin 2,c.1=1 → c=1:=fun _ h=>fX h
      rcases(by omega:a'.1=0∨a'.1=1) with K|K <;> rcases(by omega:b'.1=0∨b'.1=1) with W|W
      · simp[Y _ K,Y _ W];ring
      · simp[Y _ K,Z _ W];linear_combination be
      · simp[Z _ K,Y _ W];linear_combination -be
      · simp[Z _ K,Z _ W];ring⟩
    by_cases N:C B=true
    · simp only[zS,N,↓reduceIte];split_ifs<;>[exact ad N;exact⟨ad N,c0⟩]
    · simp[zS,N,c1,c0]
  · rw[bb];ext x y;simp only[zD,b2,sA3,qM,pM,yP,A];congr 1
    rw[←pF2 univ (fun i=>i∈zH d),xC2 (∏ _∈uV.filter (fun i=>i∈zH d),_),
     pO fun i hi=>by
      have hn:i∉zH d:=(F1 hi).2
      have K:d i=1:=by have:=E i;simp only[zH,mF,mU,tA2] at hn;omega
      set z:CC:=V i (x i) (y i);have hz:z^d i=1:=by
       rw[←ba i,show V i=diagonal fun _=>z from xE fun a b=>by
        rw[show a=b from fX (by omega),dE];exact congrArg₂ (V i) (fX (by omega)) (fX (by omega)),
        dD,pR,cU,kF]
      rwa [K,pow_one] at hz,oX,
     show uV.filter (· ∈ zH d)=zH d from fE2 fun _ =>
      by simp,←H.2.2,Finset.prod_biUnion H.2.1,←pK2 P]
    exact pC rfl fun B _=>(pK2 B.1 _).symm
 exact⟨b0,dr E H C J,cm⟩
private lemma b3 {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i) (mp : zN d) : PC
 (qQ mp:Set (MG (zA d) CC)) ∧ zG d (qQ mp) :=
 dC a mp.2 _ fun B h=>(mp.5 B.1 (dT2 h)).2
private def ax {p : ℕ} (d : Fin p → ℕ) (B : FS (Fin p)) (b : Bool) : SM RR (MX (zB d B)
 (zB d B) CC) where
 carrier :={X | Xᴴ = -X∧X.trace=0 ∧(b=true→Xᵀ*zP d B+zP d B*X=0)}
 zero_mem':=by simp
 add_mem':=fun{X Y} hX hY =>
  ⟨by rw[jA,hX.1,hY.1,gD],by rw[trace_add,hX.2.1,hY.2.1,dZ],fun a=>by
    have c:=hX.2.2 a;have e:=hY.2.2 a;rw[tD,Matrix.add_mul,Matrix.mul_add]
    have h:Xᵀ*zP d B+Yᵀ*zP d B +(zP d B*X+zP d B*Y) =(Xᵀ*zP
     d B+zP d B*X) +
     (Yᵀ*zP d B+zP d B*Y):=by abel
    rw[h,c,e,dZ]⟩
 smul_mem':=fun r {X} hX =>
  ⟨by change(r•X)ᴴ = -(r•X);rw[jS,sV,hX.1,gS],by rw[trace_smul,hX.2.1,sZ4],fun a=>by
    rw[tS,sU,mS2,←smul_add,hX.2.2 a,sZ4]⟩
private def af {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))} (B : P)
 (X : MX (zB d B.1) (zB d B.1) CC) :
 MX (zA d) (zA d) CC :=
 yP P fun C=>if h:C=B then h▸X else 1
private lemma bo {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))} (B : P)
 (X Y : MX (zB d B.1) (zB d B.1) CC) :
 af B (X+Y)=af B X+af B Y:=by
 ext x y;simp only[af,zE,aA2]
 have a(Z:MX (zB d B.1) (zB d B.1) CC):(∏ C:P,(if h:C=B then h▸Z else 1) (fun i=>x i.1)
  (fun i=>y i.1)) =Z (fun i=>x i.1) (fun i=>y i.1) *∏ C∈uV.erase B,(1:MX (zB d C.1) (zB
  d C.1) CC) (fun i=>x i.1) (fun i=>y i.1):=by
  rw[←mQ univ _ (mU B),dP rfl];exact kA (Z _ _ * ·) (pC rfl fun C hC =>
   by rw[dN (nM hC)])
 rw[a (X+Y),a X,a Y,aA2,dX]
private lemma a6 {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))} (B : P)
 (c : CC) (X : MX (zB d B.1) (zB d B.1) CC) :
 af B (c•X)=c•af B X:=by
 ext x y;simp only[af,zE,sA3,qM]
 have a(Z:MX (zB d B.1) (zB d B.1) CC):(∏ C:P,(if h:C=B then h▸Z else 1) (fun i=>x i.1)
  (fun i=>y i.1)) =Z (fun i=>x i.1) (fun i=>y i.1) *∏ C∈uV.erase B,(1:MX (zB d C.1) (zB
  d C.1) CC) (fun i=>x i.1) (fun i=>y i.1):=by
  rw[←mQ univ _ (mU B),dP rfl];exact kA (Z _ _ * ·) (pC rfl fun C hC =>
   by rw[dN (nM hC)])
 rw[a (c•X),a X,sA3,qM,aX]
private lemma bM {p} {d : Fin p → ℕ} (c : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (a : zL (zH d) P) (B : P)
 (X Y : MX (zB d B.1) (zB d B.1) CC) :
 af B X*af B Y=af B (X*Y):=by
 simp only[af,aZ c a.2.1 (au c a)];congr 1;funext C;by_cases h:C=B;· subst h;simp
 · simp[h]
private lemma b4 {p} {d : Fin p → ℕ} (h : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (e : zL (zH d) P) {B1 B2 : P}
 (l : B1 ≠ B2) (X : MX (zB d B1.1) (zB d B1.1) CC)
 (Y : MX (zB d B2.1) (zB d B2.1) CC) :
 af B1 X*af B2 Y=af B2 Y*af B1 X:=by
 simp only[af,aZ h e.2.1 (au h e)];congr 1;funext C;by_cases a:C=B1
 · subst a;simp[l]
 · by_cases c:C=B2;· subst c;simp[a]
   · simp[a,c]
private lemma dF {p} {d : Fin p → ℕ} (c : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (a : zL (zH d) P) (B : P)
 {X : MX (zB d B.1) (zB d B.1) CC} (l : X.trace = 0) :
 (af B X).trace=0:=by
 let e:=aN c a.2.1 (au c a);simp only[trace,dG2,af,zE,←e.symm.sum_comp]
 have o f:(∏ C:P,(if h:C=B then h▸X else 1) (fun i=>e.symm f i.1) (fun i=>e.symm f i.1)) =∏ C:P,(if
  h:C=B then h▸X else 1) (f C) (f C):=
  pC rfl fun C _=>by rw[show (fun i:C.1=>e.symm f i.1)=f C from cF (aS e f) C]
 let g:(C:P)→zB d C.1→CC:=fun C u=>(if h:C=B then h▸X else 1) u u
 rw[sC rfl fun f _=>o f,←pS g]
 exact pY (mU B) (by simp only[g,↓reduceDIte];exact l)
private lemma ff {p} {d : Fin p → ℕ} (A : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (z : zL (zH d) P) (B : P)
 {j : Fin p} (o : j ∉ B.1) (X : MX (zB d B.1) (zB d B.1) CC) :
 xH j (af B X)=af B X:=by
 ext x y;by_cases h:x j=y j
 · have r(a:Fin (d j)) (C:P):(if hc:C=B then hc▸X else 1) (fun i=>update x j a i.1) (fun i=>update y
    j a i.1) =(if hc:C=B then hc▸X else 1) (fun i=>x i.1) (fun i=>y i.1):=by
    by_cases hc:C=B
    · subst hc;simp only[↓reduceDIte];congr 1<;>exact funext fun i=>uN (fun e:i.1=j=>o (e▸i.2)) _ _
    · simp only[dN hc,mA2,funext_iff];congr 1;exact propext ⟨fun c i=>by
        by_cases e:i.1=j;· exact e▸h
        · simpa[uN e] using c i,
        fun c i=>by
         by_cases e:i.1=j;· subst e;simp only[uS]
         · simp[uN e,c i]⟩
   have v:(d j:CC)≠0:=Z2 (by have:=A j;omega)
   simp[xH,h,af,zE,r,←aX,iV v]
 · simp only[xH,iN h,af,zE];symm;have w:j∈zH d:=F2 ⟨mU j,by
    by_contra D;exact h (fX (by have:=(x j).2;have:=(y j).2;omega))⟩
   obtain⟨C,l,q⟩:=yB (z.2.2▸w);have u:(⟨C,l⟩:P)≠B:=fun e=>o ((kA Subtype.val e)▸q)
   exact pY (mU (⟨C,l⟩:P)) (by rw[dN u];exact oN fun e=>h (cF e ⟨j,q⟩))
private lemma dH {m n : Type*} [FT m] [DE m] [FT n] [DE n] (a : MX m m CC →ₐ[CC] MX n n CC)
 (c : CN a) (X : MX m m CC) :
 a (exp X)=exp (a X) :=
 map_exp a c X
private lemma fg {p} {d : Fin p → ℕ} (l : ∀ i, 1 ≤ d i)
 {P : FS (FS (Fin p))} (e : zL (zH d) P) (B : P)
 (X : MX (zB d B.1) (zB d B.1) CC) :
 exp (af B X)=af B (exp X):=by
 let a:MX (zB d B.1) (zB d B.1) CC →ₐ[CC]
  MX (zA d) (zA d) CC :=
  {
   toFun:=af B
   map_one':=by
    have o:(fun C:P=>if h:C=B then h▸(1:MX (zB d B.1) (zB d B.1) CC) else 1) =
     fun C:P=>(1:MX (zB d C.1) (zB d C.1) CC):=funext fun C=>by
     by_cases h:C=B
     · subst h;exact dP rfl
     · exact dN h
    change yP P _=1;rw[o];exact bm l e.2.1 (au l e)
   map_mul':=fun X Y=>(bM l e B X Y).symm
   map_zero':=by ext x y;simp only[af,zE,zA2];exact pY (mU B) (by simp)
   map_add':=bo B
   commutes':=fun c=>by
    rw[aM,aM,a6];congr 1
    have o:(fun C:P=>if h:C=B then h▸(1:MX (zB d B.1) (zB d B.1) CC) else 1) =
     fun C:P=>(1:MX (zB d C.1) (zB d C.1) CC):=funext fun C=>by
     by_cases h:C=B
     · subst h;exact dP rfl
     · exact dN h
    change yP P _=1;rw[o];exact bm l e.2.1 (au l e)}
 have q:CN a:=cP fun x=>cP fun y =>
  fP _ fun C _=>by
   by_cases h:C=B
   · subst h;simp only[↓reduceDIte];exact(cY (fun i:C.1=>y i.1)).comp (cY (fun i:C.1=>x i.1))
   · simp only[dN h];exact cK
 have hφ:∀ m:ℕ,a ((m.factorial:CC)⁻¹•X^m) =
  (m.factorial:CC)⁻¹•(a X)^m:=fun m=>by rw[map_smul,map_pow]
 exact(dH a q X).symm
private lemma fh {n : Type*} [FT n] [DE n] {X : MX n n CC} (q : Xᴴ = -X) :
 (exp X).det=Complex.exp X.trace:=by
 let H:MX n n CC:=(-I)•X;have a:H.IsHermitian:=by change Hᴴ=H;simp[H,conjTranspose_smul,q]
 let u:MG n CC:=ay a.eigenvectorUnitary.2;have hU:u.1=(a.eigenvectorUnitary:MX n n CC):=rfl
 have r:u⁻¹.1=u.1ᴴ:=rfl;have c:X=u.1*diagonal (fun i=>I*(a.eigenvalues i:CC)) *(u⁻¹:MG n CC).1:=by
  have l:H=u.1*diagonal (fun i=>(a.eigenvalues i:CC)) *u.1ᴴ:=a.spectral_theorem
  have h:X=I•H:=by simp[H,sS2]
  calc
   X=I•(u.1*diagonal (fun i=>(a.eigenvalues i:CC)) *u.1ᴴ):=by rw[h,←l]
   _=u.1*diagonal (fun i=>I*(a.eigenvalues i:CC)) *u.1ᴴ:=by
    ext i j;simp only[sA3,mP3,dA,cT,qM,mul_ite,xZ2,sum_ite_eq',mU,↓reduceIte,fU]
    exact sC rfl fun k _=>by ring
   _=_:=rfl
 have o:X.trace=∑ i:n,I*(a.eigenvalues i:CC):=by
  rw[c,trace_mul_comm,←mA,show (u⁻¹:MG n CC).1*u.1=1 from u.inv_val,oM2,rD2]
 have e:exp X =u.1*diagonal (fun i=>exp (I*(a.eigenvalues i:CC))) *(u⁻¹:MG n CC).1:=by
  rw[c,xU2,xD,Pi.exp_def]
 rw[e,dM,dM,mul_right_comm,←dM,show u.1*(u⁻¹:MG n CC).1=1 from u.val_inv,dO,oX,dD,o,exp_sum]
 exact pC rfl fun i _=>by rw[cX2]
private lemma fi {p} {d : Fin p → ℕ} {B : FS (Fin p)} {b : Bool}
 (w : b = true → ∀ i ∈ B, d i = 2) {X : MX (zB d B) (zB d B) CC}
 (c : X ∈ ax d B b) :
 exp X∈zS d B b:=by
 have o:exp X∈UG (zB d B) CC :=a3 c.1;have h:(exp X).det=1:=by rw[fh c.1,c.2.1,cX0]
 cases b with
 | false=>exact⟨o,h⟩
 | true =>
  obtain⟨u,_,_,y⟩:=bW (w rfl);let a:MG (zB d B) CC:=ay u;have q:a.1*X*a⁻¹.1 = -Xᵀ:=by
   have v:zP d B*X = -Xᵀ*zP d B:=by simpa[neg_mul] using nR (c.2.2 rfl)
   change zP d B*X*a⁻¹.1 = -Xᵀ;rw[v,mA,show zP d B*a⁻¹.1=1 from a.val_inv,mO]
  have r:zP d B*exp X =(exp (-X))ᵀ*zP d B:=by
   have l:a.1*exp X*a⁻¹.1=exp (-Xᵀ):=by rw[←xU2,q]
   rw[←Matrix.transpose_neg,Matrix.exp_transpose] at l
   calc
    zP d B*exp X = (a.1*exp X) *((a⁻¹:MG _ CC).1*a.1):=by
     rw[show (a⁻¹:GeneralLinearGroup _ CC).1*a.1=1 from a.inv_val,mO];rfl
    _=(a.1*exp X*(a⁻¹:MG _ CC).1)*a.1:=by simp only[mA]
    _=(exp (-X))ᵀ*zP d B:=by rw[←l];rfl
  have e:exp X∈zQ d B:=⟨o,by
   rw[mA,r,←mA,←tM, ←Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl
    X)),neg_add_cancel,nX0,tO,oM2]⟩
  simp only[zS,↓reduceIte]
  split_ifs<;>[exact e;exact⟨e,h⟩]
private lemma dI :finrank RR CC=2:=by
 refine(LinearEquiv.finrank_eq (R:=RR) {
   toFun:=fun z:CC=>(z.re,z.im)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>by ext<;>simp
   invFun:=fun q=>(q.1:CC)+(q.2:CC)*I
   left_inv:=fun _=>by apply kX2<;>simp
   right_inv:=fun _=>by ext<;>simp}).trans (by simp)
private def bh (n : Type*) [FT n] :SM RR (MX n n CC) where
 carrier:={X | Xᴴ = -X}
 zero_mem':=by simp
 add_mem':=fun{X Y} hX hY=>by change(X+Y)ᴴ=_;rw[jA,hX,hY,gD]
 smul_mem':=fun r {X} hX=>by change(r•X)ᴴ=_;rw[jS,sV,hX,gS]
private def b5 (m : ℕ) :SM RR (MX (Fin m) (Fin m) CC) where
 carrier:={X | Xᵀ=X}
 zero_mem':=by simp
 add_mem':=fun{X Y} hX hY=>by change(X+Y)ᵀ=_;rw[tD,hX,hY]
 smul_mem':=fun r {X} hX=>by change(r•X)ᵀ=_;rw[tS,hX]
private def bB {n : Type*} [FT n] [DE n] (K : MX n n CC) : SM RR (MX n n CC) where
 carrier:={X | Xᴴ = -X∧Xᵀ*K+K*X=0}
 zero_mem':=by simp
 add_mem':=fun{X Y} hX hY=>⟨(bh n).add_mem hX.1 hY.1,by
  change(X+Y)ᵀ*K+K*(X+Y)=0;have a:Xᵀ*K+Yᵀ*K+(K*X+K*Y) =(Xᵀ*K+K*X)+(Yᵀ*K+K*Y):=by abel
  rw[tD,Matrix.add_mul,Matrix.mul_add,a,hX.2,hY.2,dZ]⟩
 smul_mem':=fun r {X} hX=>⟨(bh n).smul_mem r hX.1,by
  change(r•X)ᵀ*K+K*(r•X)=0;rw[tS,sU,mS2,←smul_add,hX.2,sZ4]⟩
private lemma dJ (n : Type*) [FT n] : finrank RR (bh n)=card n^2:=by
 let f:(bh n×bh n) ≃ₗ[RR] MX n n CC :=
  {
   toFun:=fun q=>q.1.1+I•q.2.1
   map_add':=fun _ _=>by ext;simp;ring
   map_smul':=fun _ _=>by ext;simp[real_smul];ring
   invFun:=fun A =>
    (⟨(2:CC)⁻¹•(A-Aᴴ),xE fun _ _=>by
     simp[conjTranspose_apply];ring⟩,
     ⟨(-I*(2:CC)⁻¹)•(A+Aᴴ),xE fun _ _=>by
      simp[conjTranspose_apply,add_comm]⟩)
   left_inv:=fun⟨⟨X,e⟩,⟨Y,hY⟩⟩=>by
    have a i j:star (X j i) = -X i j:=cF (cF e i) j;have c i j:star (Y j i) = -Y i j:=cF (cF hY i) j
    exact pE2 (sX (xE fun i j=>by
     simp only[aA2,bA3,sA3,cT,qM,star_add,sM3,conj_I,rD] at a c ⊢;simp only[a,c];ring))
     (sX (xE fun i j=>by
      simp only[aA2,sA3,cT,qM,star_add,sM3,conj_I,rD] at a c ⊢;simp only[a,c]
      linear_combination -Y i j*I_sq))
   right_inv:=fun A=>xE fun i j=>by
    simp only[aA2,bA3,sA3,cT,qM];linear_combination (-(2:CC)⁻¹*(A i j+star (A j i)))*I_sq}
 have h:=f.finrank_eq;rw[finrank_prod,Module.finrank_matrix,dI,←sq] at h;omega
private lemma dK (m : ℕ) : card {q:Fin m×Fin m // q.1<q.2}=m*(m-1)/2:=by
 rw[Fintype.card_subtype,show #(univ.filter fun q:Fin m×Fin m=>q.1<q.2) =((uV:FS (Fin
  m)).powersetCard 2).card from kB (fun q _=>{q.1,q.2}) (fun q h=>C2 ⟨subset_univ _,cR (F1 h).2.ne⟩)
  (fun a i b l e=>by
   have la:a.1.1<a.2.1:=(F1 i).2;have lb:b.1.1<b.2.1:=(F1 l).2
   have r:a.1∈({b.1,b.2} : FS (Fin m)):=e▸mH a.1 {a.2}
   have u:b.1∈({a.1,a.2} : FS (Fin m)):=e.symm▸mH b.1 {b.2}
   have v:a.2∈({b.1,b.2} : FS (Fin m)) :=e▸mJ2 (mG a.2)
   have w:b.2∈({a.1,a.2} : FS (Fin m)) :=e.symm▸mJ2 (mG b.2);simp only[mN,mS,fX2] at r u v w
   exact pE2 (fX (by omega)) (fX (by omega)))
  (fun s o=>by
   obtain⟨x,y,c,rfl⟩:=yT2 (C1 o).2;exact(lt_or_gt_of_ne c).elim (fun h=>⟨(x,y),by simp[h],rfl⟩)
    (fun h=>⟨(y,x),by simp[h],pair_comm y x⟩)),
  card_powersetCard,cU,kF,Nat.choose_two_right]
private lemma fk (m : ℕ) : finrank RR (bB (1:MX (Fin m) (Fin m) CC))=m*(m-1)/2:=by
 let Lt:={q:Fin m×Fin m // q.1<q.2};let e:bB (1:MX (Fin m) (Fin m) CC) ≃ₗ[RR] (Lt→RR) :=
  {
   toFun:=fun A q=>(A.1 q.1.1 q.1.2).re
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>funext fun _=>by simp
   invFun:=fun f=>⟨of fun i j=>if h:i<j then (f ⟨(i,j),h⟩:CC) else if h':j < i then -(f
    ⟨(j,i),h'⟩:CC) else 0,
    xE fun i j=>by
     rcases lt_trichotomy i j with h|rfl|h
     · simp[h,lt_asymm h]
     · simp
     · simp[h,lt_asymm h],
    by
     rw[mO,oM2];ext i j;rcases lt_trichotomy i j with h|rfl|h
     · simp[h,lt_asymm h]
     · simp
     · simp[h,lt_asymm h]⟩
   left_inv:=fun⟨A,r,o⟩=>sX (xE fun i j=>by
    have c a b:A b a = -A a b:=by
     have u:Aᵀ+A=0:=(by rwa [mO,oM2] at o);exact cF (cF (nL u) a) b
    have l a b:((A a b).re:CC)=A a b:=kX2 rfl (by
     have v:=kA Complex.im ((cF (cF r b) a).trans (by
      rw[nA2,c a b,gN]));simp only[cT,rD,Complex.conj_im] at v
     rw[ofReal_im];linarith)
    dsimp only[of_apply];rcases lt_trichotomy i j with h|rfl|h
    · rw[dP h,l]
    · simp[show A i i=0 from (yM (by linear_combination c i i:(2:CC)*A i i=0)).resolve_left tZ]
    · rw[dN (lt_asymm h),dP h,l,c j i])
   right_inv:=fun f=>funext fun⟨⟨_,_⟩,h⟩=>by simp[dif_pos h]}
 rw[e.finrank_eq,Module.finrank_pi,dK]
private lemma fl (m : ℕ) :finrank RR (b5 m)=m*(m+1):=by
 let e:b5 m ≃ₗ[RR] ((Fin m→CC)×({q:Fin m×Fin m // q.1<q.2}→CC)) :=
  {
   toFun:=fun A=>(fun i=>A.1 i i,fun q=>A.1 q.1.1 q.1.2)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   invFun:=fun p=>⟨of fun i j=>if h:i<j then p.2 ⟨(i,j),h⟩ else if h':j < i then p.2 ⟨(j,i),h'⟩ else
    p.1 i,
    xE fun i j=>by
     rcases lt_trichotomy i j with h|rfl|h
     · simp[h,lt_asymm h]
     · simp
     · simp[h,lt_asymm h]⟩
   left_inv:=fun⟨A,c⟩=>sX (xE fun i j=>by
    rcases lt_trichotomy i j with h|rfl|h
    · simp[h]
    · simp
    · simp only[fA,dN (lt_asymm h),dP h];exact cF (cF c i) j)
   right_inv:=fun⟨_,_⟩=>pE2 (funext fun _=>by simp) (funext fun⟨⟨_,_⟩,h⟩=>by simp[dif_pos h])}
 rw[e.finrank_eq,finrank_prod,finrank_pi_fintype,finrank_pi_fintype,sK3,sK3,cU,cU,kF,dK,dI,qM,qM]
 have a:=Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self m))
 rcases m with _|n<;>[simp;(simp only[Nat.add_sub_cancel] at a ⊢;linarith)]
private lemma fm (k : ℕ) : finrank RR (bB (aG k))=k*(2*k+1):=by
 have hω:∀(X:MX (Fin k×Fin 2) (Fin k×Fin 2) CC) p q,(Xᵀ*aG k+aG k*X) p q =(if q.2=1 then X (q.1,0) p
  else -X (q.1,1) p) +
   (if p.2=0 then X (p.1,1) q else -X (p.1,0) q):=fun X ⟨_,p2⟩ ⟨_,q2⟩=>by
  simp only[aA2,mP3,tA,aG,uT,fU2,Fin.isValue,Fin.val_zero,Fin.val_one]
  fin_cases p2<;>fin_cases q2<;>simp[Finset.sum_ite_eq]
 let o:bB (aG k)→bh (Fin k)×b5 k:=fun X =>
  (⟨of fun i j=>X.1 (i,0) (j,0),xE fun i j=>by
   simpa[conjTranspose_apply] using cF (cF X.2.1 (i,0)) (j,0)⟩,
   ⟨of fun i j=>X.1 (i,0) (j,1),xE fun i j=>by
    have c:=(hω X.1 (i,1) (j,1)).symm.trans (cF (cF X.2.2 (i,1)) (j,1))
    simp only[zA2,Fin.isValue,nO,↓reduceIte] at c
    dsimp only[Matrix.transpose_apply,of_apply];linear_combination c⟩)
 let e:bB (aG k) ≃ₗ[RR] (bh (Fin k)×b5 k) :=
  {
   toFun:=o
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   invFun:=fun⟨⟨A,l⟩,⟨B,hB⟩⟩ =>
    ⟨of fun p q=>match p.2,q.2 with
     | 0,0=>A p.1 q.1 | 0,1=>B p.1 q.1
     | 1,0 => -star (B q.1 p.1) | 1,1=>star (A p.1 q.1),
     xE fun⟨a,p2⟩ ⟨q1,q2⟩=>by
      fin_cases p2<;>fin_cases q2<;>simp[conjTranspose_apply,
       show (starRingEnd CC) (A q1 a) = -A a q1 from cF (cF l a) q1,
       show (starRingEnd CC) (A a q1) = -A q1 a from cF (cF l q1) a,
       show B q1 a=B a q1 from cF (cF hB a) q1],
     xE fun⟨a,p2⟩ ⟨q1,q2⟩=>by
      rw[hω,zA2];fin_cases p2<;>fin_cases q2<;>simp[
       show (starRingEnd CC) (A q1 a) = -A a q1 from cF (cF l a) q1,
       show (starRingEnd CC) (A a q1) = -A q1 a from cF (cF l q1) a,
       show B q1 a=B a q1 from cF (cF hB a) q1]⟩
   left_inv:=fun⟨X,r,hXω⟩=>sX (xE fun⟨a,p2⟩ ⟨q1,q2⟩=>by
    dsimp only[o,of_apply];fin_cases p2<;>fin_cases q2
    · rfl
    · rfl
    · simp[show star (X (q1,0) (a,1)) = -X (a,1) (q1,0) from cF (cF r (a,1)) (q1,0)]
    · have c:=(hω X (a,0) (q1,1)).symm.trans (cF (cF hXω (a,0)) (q1,1))
      simp only[zA2,Fin.isValue,↓reduceIte] at c
      exact(cF (cF r (q1,0)) (a,0)).trans (by rw[nA2];exact neg_eq_of_add_eq_zero_right c))
   right_inv:=fun⟨⟨_,_⟩,⟨_,_⟩⟩=>pE2 (sX rfl) (sX rfl)}
 rw[e.finrank_eq,finrank_prod,dJ,kF,fl];ring
private lemma dQ {p} {d : Fin p → ℕ} (hd : ∀ i, 1 ≤ d i)
 {B : FS (Fin p)} {b : Bool} (hb : b = true → 3 ≤ #B ∧ ∀ i ∈ B, d i = 2) :
 finrank RR (ax d B b)=zT d B b:=by
 have a1:b=true→∀ X:MX (zB d B) (zB d B) CC,
  Xᵀ*zP d B+zP d B*X=0→X.trace=0:=fun F X y=>by
  obtain⟨_,_,O⟩:=bW (d:=d) (B:=B) (hb F).2;let Ji:=((-1:CC) ^ #B)•zP d B
  have hR:zP d B*Ji=1:=by simp[Ji,O,sS2,←mul_pow]
  have hL:Ji*zP d B=1:=(by simp[Ji,O,sS2,←mul_pow]);have l:=kA (fun M=>(M*Ji).trace) y
  simp only[dX,zM,trace_add,trace_zero,mA,hR,mO,Matrix.trace_transpose] at l
  rw[trace_mul_comm (zP d B),mA,hL,mO] at l
  exact(yM (by linear_combination l:(2:CC)*X.trace=0)).resolve_left tZ
 have J:∀{m:Type} [FT m] [DE m] (e:zB d B≃m)
  (W:MX (zB d B) (zB d B) CC) (K:MX m m CC),
  W∈UG _ CC →
  reindex e e (Wᵀ*zP d B*W)=K→b=true →
  finrank RR (ax d B true)=finrank RR (bB K) :=
  fun e W K o ac F=>by
   have z:Wᴴ*W=1:=J1 o;have w:W*Wᴴ=1:=yU o
   have N:Wᴴᵀ*Wᵀ=1:=by simpa only[tM,tO] using kA Matrix.transpose w
   have Z:∀ X Y:MX (zB d B) (zB d B) CC,reindex e e X*reindex e e Y=reindex e e (X*Y) :=
    fun _ _=>xE fun _ _=>by simp[mP3,←e.sum_comp]
   have y(X:MX (zB d B) (zB d B) CC):Xᵀ*zP d B+zP d B*X=0 ↔(reindex e e
    (Wᴴ*X*W))ᵀ*K +K*reindex e e (Wᴴ*X*W)=0:=by
    rw[←ac,show (reindex e e _)ᵀ=reindex e e (Wᴴ*X*W)ᵀ from rfl,Z,Z,show ∀ A C,reindex e e A+reindex
     e e C=reindex e e (A+C) from
      fun _ _=>rfl,show (Wᴴ*X*W)ᵀ *(Wᵀ*zP d B*W)+(Wᵀ*zP d B*W) *(Wᴴ*X*W)=Wᵀ *
       ((Xᵀ*zP d B+zP d B*X)*W) by
      simp only[tM,mA];rw[←mA Wᴴᵀ,N,oM2, ←mA W,w,oM2];simp[mul_add,add_mul,mA]]
    exact⟨fun h=>by simp[h],fun h=>by
     have h2:=kA (fun M=>Wᴴᵀ*M*Wᴴ) (xE fun u v=>by
       simpa using cF (cF h (e u)) (e v) :
       Wᵀ*((Xᵀ*zP d B+zP d B*X)*W)=0)
     simp only[mZ,zM] at h2
     rwa [←mA,N,oM2,mA,w,mO] at h2⟩
   exact LinearEquiv.finrank_eq {
     toFun:=fun X=>⟨reindex e e (Wᴴ*X.1*W),
     xE fun i j=>cF (cF (show (Wᴴ*X.1*W)ᴴ = -(Wᴴ*X.1*W) by
      simp[conjTranspose_mul,X.2.1,mA]) (e.symm i)) (e.symm j),
     (y X.1).mp (X.2.2.2 rfl)⟩
     invFun:=fun Y=>by
      let X:=W*reindex e.symm e.symm Y.1*Wᴴ;have P:reindex e e (Wᴴ*X*W)=Y.1:=by
       simp only[X,mA,z,mO];rw[←mA,z,oM2];ext;simp
      exact⟨X,by simp[X,conjTranspose_mul,Y.2.1,Matrix.submatrix_neg,mA],a1 F X ((y X).mpr
                  (P▸Y.2.2)),fun _=>(y X).mpr (P▸Y.2.2)⟩
     map_add':=fun _ _=>sX (by ext;simp[mul_add,add_mul])
     map_smul':=fun _ _=>sX (by ext;simp[real_smul])
     left_inv:=fun X=>sX (by
      dsimp only;rw[show reindex e.symm e.symm (reindex e e _) =Wᴴ*X.1*W by ext;simp]
      simp only[mA,w,mO];rw[←mA,w,oM2])
     right_inv:=fun Y=>sX (by
      dsimp only;simp only[mA,z,mO];rw[←mA,z,oM2];ext;simp)}
 have U:card (zB d B)=zC d B:=(by simp[zC,Finset.prod_attach]);cases b with
 | false =>
  let S:=bh (zB d B);let G:S →ₗ[RR] RR :=
   ⟨⟨fun X=>X.1.trace.im,fun _ _=>by simp⟩,fun _ _=>by simp[real_smul]⟩
  have a2:(ax d B false).comap S.subtype=ker G:=Submodule.ext fun X =>
   ⟨fun h=>by have l:X.1.trace=0:=h.2.1;change X.1.trace.im=0;rw[l];rfl,fun h=>⟨X.2,kX2 (by
     have l:=kA Complex.re
      ((Matrix.trace_conjTranspose X.1).symm.trans (by rw[X.2,Matrix.trace_neg]))
     simp only[rD,conj_re,neg_re] at l;change X.1.trace.re=0;linarith) h,fun hc=>by cases hc⟩⟩
  have aa:Function.Surjective G:=fun r =>
   let a:zB d B:=fun i=>⟨0,hd i.1⟩
   ⟨⟨Matrix.single a a ((r:CC)*I),xE fun u v=>by
    by_cases h:v=a∧u=a
    · rcases h with ⟨rfl,rfl⟩;simp[RCLike.star_def,mul_comm]
    · simp only[cT,nA2,sG2,iN fun q:a=v∧a=u=>h ⟨q.1.symm,q.2.symm⟩,iN fun q:a=u∧a=v=>h
       ⟨q.2.symm,q.1.symm⟩,sZ2,neg_zero]⟩,
    by
     change(∑ x,Matrix.single a a ((r:CC)*I) x x).im=r;simp[sG2]⟩
  have h1:=LinearMap.finrank_range_add_finrank_ker G
  rw[LinearMap.range_eq_top.mpr aa,finrank_top,finrank_self,←a2,(eJ S.subtype
   (Submodule.injective_subtype S) _).finrank_eq,Submodule.map_comap_eq_self (by
   rw[Submodule.range_subtype];exact fun _ h=>h.1),dJ,U] at h1
  simp only[zT,bF2,↓reduceIte];omega
 | true =>
  obtain⟨h3,H⟩:=hb rfl;have ab:zC d B=2 ^ #B:=by rw[zC,pC rfl fun i hi=>H i hi,pR]
  have V:2 ^ #B=2*2^(#B-1):=by
   cases c : #B<;>[omega;simp[pow_succ']]
  by_cases D:Odd #B
  · obtain⟨e,W,o,E⟩:=dB H D;rw[J e W _ o E rfl,fm,zT,iP rfl,iP D,V]
  · obtain⟨W,o,E⟩:=cr H (not_odd_iff_even.mp D);let e:=(Fintype.equivFin (zB d B)).trans (fG
     U)
    rw[J e W 1 o (xE fun i j=>by
     simpa[mA2,e.symm.injective.eq_iff] using cF (cF E (e.symm i)) (e.symm j)) rfl,
     fk,zT,iP rfl,iN D,ab,
     show 2 ^ #B*(2 ^ #B-1)=2*(2^(#B-1)*(2 ^ #B-1)) by
      rw[←Nat.mul_assoc,←V],Nat.mul_div_cancel_left _ (by omega)]
private lemma dU {p} {d : Fin p → ℕ} {B : FS (Fin p)} {b : Bool}
 {U V : MX (zB d B) (zB d B) CC}
 (e : U ∈ ax d B b) (h : V ∈ ax d B b) :
 U*V-V*U∈ax d B b :=
 ⟨by rw[jB,jM,jM,e.1,h.1,nM2,mN2,gN,nM2,mN2,gN,neg_sub],by rw[trace_sub,trace_mul_comm U V,bS2],
  fun i=>by
   have a:Uᵀ*zP d B = -(zP d B*U) :=nL (e.2.2 i)
   have c:Vᵀ*zP d B = -(zP d B*V) :=nL (h.2.2 i)
   have l:(U*V)ᵀ*zP d B=zP d B*(V*U):=by rw[tM,mA,a,mN2,←mA,c,nM2,gN,mA]
   have o:(V*U)ᵀ*zP d B=zP d B*(U*V):=by rw[tM,mA,c,mN2,←mA,a,nM2,gN,mA]
   rw[transpose_sub,bX,l,o,xB];abel⟩
private lemma cs {p} {d : Fin p → ℕ} {B : FS (Fin p)} {b : Bool}
 (H : b = true → ∀ i ∈ B, d i = 2) (j : B) {A : MX (Fin (d j.1)) (Fin (d j.1)) CC}
 (E : Aᴴ = -A) (z : A.trace = 0) :
 (of fun u v:zB d B =>
  ∏ k:B,(if h:k=j then h▸A else 1) (u k) (v k))∈ax d B b:=by
 let XB:MX (zB d B) (zB d B) CC :=
  of fun u v=>∏ k:B,(if h:k=j then h▸A else 1) (u k) (v k)
 refine⟨?_,?_,fun F => ?_⟩
 · ext u v;simp only[cT,nA2,fA,star_prod,←mQ _ _ (mU j),sM3]
   have G:star (A (v j) (u j)) = -A (u j) (v j):=cF (cF E (u j)) (v j)
   simp only[↓reduceDIte,G,neg_mul,neg_inj];refine kA (A (u j) (v j) * ·) (pC rfl fun k l => ?_)
   have K:=nM l;rw[dN K];simp[mA2,eq_comm]
 · let o:zB d B≃Fin (d j.1)×(∀ k : {k:B // k≠j},Fin (d k.1.1)) :=
    ⟨fun u=>(u j,fun k=>u k.1),fun q k=>if h:k=j then h▸q.1 else q.2 ⟨k,h⟩,fun u=>funext fun k=>by
      dsimp only;by_cases h:k=j;· subst h;exact dP rfl
      · rw[dN h],
     fun⟨a,r⟩=>pE2 (by simp) (funext fun k=>by simp[k.2])⟩
   simp only[trace,dG2,fA,←o.symm.sum_comp,uT]
   have J:∀ a (r:∀ k : {k:B // k≠j},Fin (d k.1.1)),(∏ k:B,(if h:k=j then h▸A else 1) (o.symm (a,r)
    k) (o.symm (a,r) k))=A a a :=
    fun a r=>by rw[←mQ _ _ (mU j),dP rfl,pO fun k l=>by simp[nM l],xO];simp[o]
   simp_rw[J,sK3,nU,←fU];rw[show ∑ a,A a a=0 from z,xZ2]
 · let e:Fin 2≃Fin (d j.1):=fG (H F j.1 j.2).symm
   have y:A (e 0) (e 0)+A (e 1) (e 1)=0:=by simpa[trace,←e.sum_comp,Fin.sum_univ_two] using z
   ext u v;simp only[aA2,zA2,mP3,tA,zP,fA];simp_rw[←pM]
   let C:(k:B)→Fin (d k.1)→CC:=fun k x =>
    (if h:k=j then h▸A else 1) x (u k) * (if x.1=0∧(v k).1=1 then 1 else if x.1=1∧(v k).1=0 then -1
     else 0)
   let D:(k:B)→Fin (d k.1)→CC:=fun k x =>
    (if (u k).1=0∧x.1=1 then 1 else if (u k).1=1∧x.1=0 then -1 else 0) * (if h:k=j then h▸A else 1)
     x (v k)
   rw[←pS C,←pS D];dsimp only[C,D];rw[←mQ _ _ (mU j), ←mQ _ _ (mU j)]
   have M:∀ k∈(uV:FS B).erase j,(∑ x,(if h:k=j then h▸A else 1) x (u k) *(if x.1=0∧(v k).1=1 then
    (1:CC) else if x.1=1∧(v k).1=0 then -1 else 0)) =∑ x,(if (u k).1=0∧x.1=1 then 1 else if (u
    k).1=1∧x.1=0 then -1 else 0) *
     (if h:k=j then h▸A else 1) x (v k):=fun k l=>by
    simp only[dN (nM l),mA2,ite_mul,oX,zX,mul_ite,xO,xZ2]
    rw[sG (u k) (fun x _ w=>by simp[w]) (by simp),sG (v k) (fun x _ w=>by simp[w]) (by simp)];simp
   rw[pC rfl M,←dX];refine mul_eq_zero_of_left ?_ _
   simp only[↓reduceDIte,←e.sum_comp,fU2];set a:=u j;set b:=v j;rw[←aS e a,←aS e b]
   have N:∀ c:Fin 2,(e c).1=c.1:=fun _=>rfl
   simp only[N];generalize e.symm a=a';generalize e.symm b=b'
   fin_cases a'<;>fin_cases b'
   · simp
   · simp;linear_combination y
   · simp;linear_combination -y
   · simp
private lemma dV {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))} (D : zL (zH d) P)
 (B : P) (j : B.1)
 (A : MX (Fin (d j.1)) (Fin (d j.1)) CC) :
 ag j.1 A=af B (of fun u v=>∏ k:B.1,(if h:k=j then h▸A else 1) (u k) (v k)):=by
 ext x y;simp only[ag,zD,af,zE]
 rw[←mQ _ _ (mU j.1),dP rfl, ←mQ _ _ (mU B),dP rfl];simp only[fA]
 rw[←mQ _ _ (mU j),dP rfl,aX];congr 1;by_cases l:∀ i≠j.1,x i=y i
 · rw[pO fun i o=>by simp[nM o,mA2,l i (nM o)],
    pO fun k a=>by simp[nM a,mA2,l k.1 fun e=>nM a (sX e)],
    pO fun C hC=>by
     rw[dN (nM hC),show (fun k:C.1=>y k.1)=fun k:C.1=>x k.1 from (funext fun k =>
      l k.1 fun e=>D1 (D.2.1 C.2 B.2 (kN3 (nM hC))) k.2 (e▸j.2)).symm];exact oE _,
    oX]
 · obtain⟨i,q,c⟩:∃ i≠j.1,x i≠y i:=by
    by_contra h;exact l fun i o=>bK fun n=>h ⟨i,o,n⟩
   rw[pY (wE ⟨q,mU i⟩) (by simp[q,oN c])];symm;by_cases w:i∈B.1
   · have a:(⟨i,w⟩:B.1)≠j:=fun e=>q (kA Subtype.val e)
     exact mul_eq_zero_of_left (pY (wE ⟨a,mU _⟩) (by simp[a,oN c])) _
   · have F:i∈zH d:=F2 ⟨mU i,by
      by_contra G;exact c (fX (by have:=(x i).2;have:=(y i).2;omega))⟩
     obtain⟨C,E,z⟩:=yB (D.2.2▸F);have r:(⟨C,E⟩:P)≠B:=fun e=>w ((kA Subtype.val e)▸z)
     exact mP2 _ (pY (wE ⟨r,mU _⟩) (by rw[dN r];exact oN fun e=>c (cF e ⟨i,z⟩)))
private lemma ct {p} {d : Fin p → ℕ} (l : ∀ i, 1 ≤ d i) (mp : zN d) :
 let dm:mp.1→Bool:=fun B=>decide (B.1∈mp.3)
 let o:SM RR (MX (zA d) (zA d) CC) :=
  span RR {I•(1:MX (zA d) (zA d) CC)} ⊔⨆ B:mp.1,(ax d B.1 (dm B)).map ({
     toFun:=af B
     map_add':=bo B
     map_smul':=fun(r:RR) X=>a6 B (r:CC) X} :
     MX (zB d B.1) (zB d B.1) CC →ₗ[RR] MX (zA d) (zA d) CC)
 xC (zA d) (gM (qQ mp)) =(xP mp:Set _)
  ∧o=xP mp ∧finrank RR (xP mp) =
   1+∑ B∈mp.1,zT d B (decide (B∈mp.3)):=by
 intro dm o;have E:=mp.2
 have a2:∀ B:mp.1,dm B=true→3≤#B.1∧∀ i∈B.1,d i=2 :=fun B hb=>mp.5 B.1 (dT2 hb)
 have ef:∀ g∈qQ mp,g.1∈UG (zA d) CC :=fun g P=>by
   change g∈(qQ mp:Set _) at P;rw[aW l mp] at P;obtain⟨z,M,hz,hM,e⟩:=P
   exact e▸aU hz (bz l E.2.1 (au l E) fun B=>(bd (fun hb=>(a2 B hb).2)).1 (hM B))
 have hS:bJ (zA d) (gM (qQ mp)) :={
   isClosed:=((e7 l mp).image uC2).isClosed
   subset_unitary:=fun _ ⟨g,P,e⟩=>e▸ef g P
   one_mem:=⟨1,(qQ mp).one_mem,rfl⟩
   mul_mem:=fun⟨g1,gy,e1⟩ ⟨g2,h2q,e2⟩ =>
    ⟨g1*g2,(qQ mp).mul_mem gy h2q,by
     dsimp only at e1 e2 ⊢;rw[uW,e1,e2]⟩
   inv_mem:=fun⟨g,P,e⟩=>⟨g⁻¹,(qQ mp).inv_mem P,by
    subst e;exact uI2 (show g.1ᴴ*g.1=1 from J1 (ef g P))⟩}
 obtain⟨LG,b1,bb,ep,_⟩:=bU hS;let ad:(B:mp.1)→MX (zB d B.1) (zB d B.1) CC →ₗ[RR]
  MX (zA d) (zA d) CC:=fun B =>
  {
   toFun:=af B
   map_add':=bo B
   map_smul':=fun r X=>a6 B (r:CC) X}
 have ac:o≤LG:=by
  refine sup_le ?_ (iSup_le fun B => ?_)
  · rw[sL2,←sK2,b1];refine⟨by simp[conjTranspose_smul],fun t => ?_⟩
    have ev:exp ((t:CC)•(I•(1:MX (zA d) (zA d) CC))) =Complex.exp ((t:CC)*I)•1:=by
     have gR:((t:CC)•(I•(1:MX (zA d) (zA d) CC))) =diagonal fun _=>(t:CC)*I:=by
      ext a b;by_cases h:a=b<;>simp[h]
     rw[gR,xD];ext a b;by_cases h:a=b
     · subst h;simp only[dE,sA3,oE,qM,xO,cX2];exact map_exp (Pi.evalRingHom _ a) (cY a) _
     · simp[h,diagonal_apply_ne]
    have hu:Complex.exp ((t:CC)*I)•(1:MX (zA d) (zA d) CC) ∈UG (zA d) CC :=aU
     (nI t) (qO _)
    refine(⟨ay hu,?_,ev.symm⟩:_∈gM _)
    rw[aW l mp]
    exact⟨Complex.exp ((t:CC)*I),fun _=>1,nI t,fun C=>(bd (fun hb=>(a2 C hb).2)).2.2.1,by
     simp[ay,bm l E.2.1 (au l E)]⟩
  · rintro _ ⟨X,hX,rfl⟩;rw[←sK2,b1];have g0:(af B X)ᴴ = -af B X:=by
     change(yP mp.1 _)ᴴ=_;rw[bn,←oN2 CC,←a6];congr 1;funext C;by_cases h:C=B
     · subst h;simp[hX.1]
     · simp[h]
    refine⟨g0,fun t => ?_⟩
    have h3:(t:CC)•X∈ax d B.1 (dm B) :=(ax d B.1 (dm B)).smul_mem t hX
    have e0:=fi (fun hb=>(a2 B hb).2) h3
    have ev:exp ((t:CC)•af B X) =af B (exp ((t:CC)•X)):=by rw[←a6,fg l E B]
    have hu:af B (exp ((t:CC)•X)) ∈UG (zA d) CC :=bz l E.2.1 (au l E) fun C=>by
      by_cases h:C=B
      · subst h;simpa using (bd (fun hb=>(a2 C hb).2)).1 e0
      · simp[h]
    refine(⟨ay hu,?_,ev.symm⟩:_∈gM _)
    rw[aW l mp]
    refine⟨1,fun C=>if h:C=B then h▸exp ((t:CC)•X) else 1,norm_one,fun C => ?_,by simp[ay,af]⟩
    by_cases h:C=B
    · subst h;simpa using e0
    · simp only[dN h];exact(bd (fun hb=>(a2 C hb).2)).2.2.1
 have b2:∀ j:Fin p,aF d j⊆(o:Set _):=by
  rintro j _ ⟨A,gC,gg,rfl⟩;by_cases gs:j∈zH d
  · obtain⟨B,c3,d2⟩:=yB (E.2.2▸gs);rw[dV E ⟨B,c3⟩ ⟨j,d2⟩ A]
    exact uR (iM ⟨B,c3⟩ ⟨_,cs (fun h=>(a2 ⟨B,c3⟩ h).2) ⟨j,d2⟩ gC gg,rfl⟩)
  · have h1:d j=1:=by
     simp only[zH,mF,mU,tA2] at gs
     have:=l j;omega
    have gz:A=0:=xE fun a b=>by
     have:a=b:=fX (by omega);subst this
     simpa[trace,show (univ:FS (Fin (d j)))={a} from fE2 fun c=>by simp[fX2];omega] using gg
    rw[show ag j A=0 from xE fun x y =>
     pY (mU j) (by simp[gz])];exact o.zero_mem
 have c1:∀ X∈o,∀ Y∈o,X*Y-Y*X∈o:=by
  intro X hX Y hY;have g3:∀(B1 B2:mp.1) (U:MX (zB d B1.1) (zB d B1.1) CC)
   (V:MX (zB d B2.1) (zB d B2.1) CC),
   U∈ax d B1.1 (dm B1)→V∈ax d B2.1 (dm B2) →
   ad B1 U*ad B2 V-ad B2 V*ad B1 U∈o:=fun B1 B2 U V hU hV=>by
   by_cases hB:B1=B2
   · subst hB;have g6:af B1 U*af B1 V-af B1 V*af B1 U =af B1 (U*V-V*U):=by
      rw[bM l E,bM l E,bE2, ←oN2 CC (af B1 (V*U)),←a6,←bo,oN2,←bE2]
     change af B1 U*af B1 V-af B1 V*af B1 U∈o;rw[g6];exact uR (iM B1 ⟨U*V-V*U,dU hU hV,rfl⟩)
   · change af B1 U*af B2 V-af B2 V*af B1 U∈o;rw[b4 l E hB,bS2];exact o.zero_mem
  have hL:o≤o.comap ({
    toFun:=fun W=>W*Y-Y*W
    map_add':=fun a b=>by simp only[dX,xD2];abel
    map_smul':=fun(r:RR) a=>by
     change((r:CC)•a)*Y-Y*((r:CC)•a)=(r:CC)•(a*Y-Y*a);rw[sU,mS2,smul_sub]} :
    MX (zA d) (zA d) CC →ₗ[RR] _):=by
   refine sup_le ?_ (iSup_le fun B1 => ?_)
   · rw[sL2];change(I•(1:MX _ _ CC))*Y-Y*(I•1)∈o;rw[sU,oX,mS2,xO,bS2];exact o.zero_mem
   · rintro _ ⟨U,hU,rfl⟩;change ad B1 U*Y-Y*ad B1 U∈o
     have hR:o≤o.comap ({
       toFun:=fun W=>ad B1 U*W-W*ad B1 U
       map_add':=fun a b=>by simp only[dX,xD2];abel
       map_smul':=fun(r:RR) a=>by
        change ad B1 U*((r:CC)•a)-((r:CC)•a)*ad B1 U =(r:CC)•(ad B1 U*a-a*ad B1 U)
        rw[mS2,sU,smul_sub]} :
       MX (zA d) (zA d) CC →ₗ[RR] _):=by
      refine sup_le ?_ (iSup_le fun B2 => ?_)
      · rw[sL2];change ad B1 U*(I•1)-(I•1)*ad B1 U∈o;rw[mS2,xO,sU,oX,bS2];exact o.zero_mem
      · rintro _ ⟨V,hV,rfl⟩;exact g3 B1 B2 U V hU hV
     exact hR hY
  exact hL hX
 have a1:I•(1:MX (zA d) (zA d) CC)∈o :=mem_sup_left (mem_span_singleton_self _)
 obtain⟨eC,eA,_⟩:=bV l o (fun X hX=>bb X (ac hX)) a1 b2 c1
 obtain⟨c5,d3,_⟩:=bV l LG bb (ac a1) (fun j=>(b2 j).trans ac) ep
 let Z:=az;let J (S:FS (Fin p)):MX (zA d) (zA d) CC :=
  zD fun i=>if i∈S then Z (d i) else 1
 have f8 m:(Z m)ᴴ=Z m:=(bl m).1;have cj{m}:2≤m→(Z m).trace=0:=(bl m).2
 have aA:∀{S},S⊆zH d→I•J S∈iT d S :=fun{S} hS=>bf l _
   (fun i=>by by_cases h:i∈S<;>simp[h,f8])
   (fun i H=>by simp[H,cj (F1 (hS H)).2]) (fun i H=>iN H)
 have bt S:J S=diagonal fun x=>J S x x:=xE fun u v=>by
  by_cases h:u=v;· subst h;simp
  · rw[dN2 _ h];obtain⟨i,H⟩:=V1 h;refine pY (mU i) ?_
    by_cases hs:i∈S<;>simp[hs,Z,az,diagonal_apply_ne _ H,oN H]
 have ba:∀(B:mp.1) {S:FS (Fin p)},S.Nonempty→S⊆B.1→(B.1∈mp.3→Odd #S) →
  I•J S∈o:=fun B {S} ⟨s0,hs0⟩ hSB hSodd=>by
  let fb:zB d B.1→CC:=fun u=>∏ k:B.1,if k.1∈S then Z (d k.1) (u k) (u k) else 1
  let ZB:MX (zB d B.1) (zB d B.1) CC:=I•diagonal fb;have g6:I•J S=af B ZB:=by
   rw[a6];refine kA _ (xE fun x y => ?_)
   simp only[J,zD,af,zE];rw[←pF2 univ (· ∈ B.1), ←mQ _ _ (mU B),
    show uV.filter (· ∈ B.1)=B.1 from fE2 fun _=>by simp,dP rfl,
    ←pK2 B.1]
   have gE:(∏ k:B.1,(if k.1∈S then Z (d k.1) else 1) (x k.1) (y k.1)) =
    diagonal fb (fun i=>x i.1) (fun i=>y i.1):=by
    by_cases h:(fun i:B.1=>x i.1)=(fun i:B.1=>y i.1)
    · rw[←h,dE];refine pC rfl fun k _ => ?_
      rw[show y k.1=x k.1 from (cF h k).symm];by_cases hs:k.1∈S<;>simp[hs]
    · rw[dN2 _ h];obtain⟨k,K⟩:=V1 h;refine pY (mU k) ?_
      by_cases hs:k.1∈S<;>simp[hs,Z,az,diagonal_apply_ne _ K,oN K]
   rw[gE];refine kA _ ?_
   by_cases ho:∀ i∉B.1,x i=y i
   · rw[pO fun i H=>by
      have hn:=(F1 H).2;rw[iN fun h=>hn (hSB h),ho i hn,oE],
      pO fun C hC=>by
       have he:(fun i:C.1=>x i.1)=(fun i:C.1=>y i.1) :=funext fun i=>ho i.1 fun h=>D1
         (E.2.1 C.2 B.2 (kN3 (nM hC))) i.2 h
       rw[dN (nM hC),he,oE]]
   · obtain⟨i,g8,O⟩:∃ i∉B.1,x i≠y i:=by
      by_contra h;exact ho fun i H=>bK fun n=>h ⟨i,H,n⟩
     rw[pY (F2 ⟨mU i,g8⟩) (by rw[iN fun h=>g8 (hSB h),oN O])]
     obtain⟨C,gH,gq⟩:=yB (E.2.2▸show i∈zH d from F2 ⟨mU i,by
       by_contra h;exact O (fX (by have:=(x i).2;have:=(y i).2;omega))⟩)
     have d0:(⟨C,gH⟩:mp.1)≠B:=fun h=>g8 (kA Subtype.val h▸gq)
     exact(pY (wE ⟨d0,mU _⟩) (by rw[dN d0];exact oN fun h=>O (cF h ⟨i,gq⟩))).symm
  refine g6▸uR (iM B ⟨ZB,⟨?_,?_,fun hb => ?_⟩,rfl⟩)
  · have gU u:star (fb u)=fb u:=by
     simp only[fb,star_prod];refine pC rfl fun k _ => ?_
     by_cases h:k.1∈S<;>simp only[h,Z,az,dE]<;>split_ifs<;>simp
    simp only[ZB,jS,cD2,rD,conj_I,neg_smul,show star fb=fb from funext gU]
  · simp only[ZB,trace_smul,rD2,fb,smul_eq_zero];right;rw[←pS (fun(k:B.1) (a:Fin (d k.1)) =>
     if k.1∈S then Z (d k.1) a a else (1:CC))]
    refine pY (mU (⟨s0,hSB hs0⟩:B.1)) ?_
    have gZ:s0∈zH d:=E.2.2▸wB ⟨B.1,B.2,hSB hs0⟩;simp only[iP hs0];exact cj (F1 gZ).2
  · have c7:=dT2 hb;have eU:=(mp.5 B.1 c7).2
    ext u v;simp only[ZB,tS,Matrix.diagonal_transpose,sU,mS2,aA2,sA3,zA2,qM,Matrix.diagonal_mul,
     Matrix.mul_diagonal,←xD2];refine mP2 _ ?_
    by_cases gm:zP d B.1 u v=0;· simp[gm]
    have gV:fb u=(-1:CC) ^ #S*fb v:=by
     have gQ : #(uV.filter fun k:B.1=>k.1∈S)=#S :=kB (fun k _=>k.1) (fun _ h=>(F1 h).2)
       (fun _ _ _ _=>sX) (fun i H=>⟨⟨i,hSB H⟩,by simp[H],rfl⟩)
     have gX:(∏ k:B.1,if k.1∈S then (-1:CC) else 1)=(-1:CC) ^ #S:=by
      rw[←pF2 univ (fun k:B.1=>k.1∈S),pC rfl fun k K=>iP (F1 K).2,pR,gQ,pO fun k K=>iN (F1 K).2,xO]
     rw[←gX];simp only[fb,←pM];refine pC rfl fun k _ => ?_
     have gw:=(pN2 gm) k (mU k);by_cases hs:k.1∈S
     · simp only[iP hs,Z,az,dE];split_ifs at gw with h1 h2
       · simp[h1.1,h1.2]
       · simp[h2.1,h2.2]
       · exact(gw rfl).elim
     · simp[hs]
    rw[gV,Odd.neg_one_pow (hSodd c7)];ring
 have cm:xN mp⊆xN eC:=fun S hSm=>by
  have N:=yP2 (F1 hSm).1;rw[←bg l eC S N,←eA];have gb:I•J S∈o:=by
   rcases S.eq_empty_or_nonempty with rfl|O
   · simpa[J,tensorProd_one] using a1
   · rcases(F1 hSm).2 with rfl|⟨B,c3,hSB,gL⟩
     · exact(Finset.not_nonempty_empty O).elim
     · exact ba ⟨B,c3⟩ O hSB gL
  exact fun Y hY=>bL l (fun X hX=>bb X (ac hX)) (fun j G hG X hX=>c1 G (b2 j hG) X hX) N (aA N)
   (fun h0=>by
    have gp:=cF (cF h0 fun i=>⟨0,l i⟩) fun i=>⟨0,l i⟩
    simp only[sA3,zA2,qM,J,zD] at gp;refine mN3 iZ (pN3 fun i _ => ?_) gp
    by_cases H:i∈S<;>simp[H,Z,az]) gb hY
 have cA:xN eC⊆xN c5:=fun S hSm=>by
  have N:=yP2 (F1 hSm).1;rw[←bg l c5 S N,←d3];exact((bg l eC S N).mpr hSm).trans (eA▸ac)
 have an(S:FS (Fin p)):exp (((pi/4:RR):CC)•(I•J S)) =diagonal fun x=>Complex.exp (((pi/4:RR):CC)*I*J
  S x x):=by
  rw[show ((pi/4:RR):CC)•(I•J S) =diagonal fun y=>((pi/4:RR):CC)*I*J S y y by
    conv_lhs=>rw[bt S]
    ext a b;by_cases h:a=b<;>simp[h,aX],xD]
  refine kA diagonal (funext fun x => ?_)
  rw[show exp (fun y=>((pi/4:RR):CC)*I*J S y y) x =exp (((pi/4:RR):CC)*I*J S x x) from map_exp
   (Pi.evalRingHom _ x) (cY x) _,←cX2]
 have c0:Complex.exp (((pi/4:RR):CC)*I +((pi/4:RR):CC)*I) ≠Complex.exp (-(((pi/4:RR):CC)*I) +
  -(((pi/4:RR):CC)*I)):=fun h=>by
  rw[show ((pi/4:RR):CC)*I+((pi/4:RR):CC)*I =((pi/2:RR):CC)*I by push_cast;ring,
   show -(((pi/4:RR):CC)*I) + -(((pi/4:RR):CC)*I) =((-(pi/2):RR):CC)*I by push_cast;ring,
   exp_mul_I,exp_mul_I] at h
  have:=kA Complex.im h;simp at this;linarith
 have aB:∀{S:FS (Fin p)},S⊆zH d →∀(B1 B2:mp.1),B1≠B2→∀ j∈S∩B1.1,∀ k∈S∩B2.1,
  S∉xN c5:=fun{S} N B1 B2 hBne j hj k K hSm2=>by
  have f5:j≠k:=fun h=>D1 (E.2.1 B1.2 B2.2 (kN3 hBne)) (K1 hj).2 (h▸(K1 K).2)
  have hLG_mem:I•J S∈xC (zA d) (gM (qQ mp)):=by
   rw[←b1,d3];exact(bg l c5 S N).mpr hSm2 (aA N)
  obtain⟨g,P,fQ⟩:=hLG_mem.2 (pi/4);change g∈(qQ mp:Set _) at P;rw[aW l mp] at P
  obtain⟨z,M,_,_,g7⟩:=P;have h6:2≤d j:=(F1 (N (K1 hj).1)).2;have h7:2≤d k:=(F1 (N (K1 K).1)).2
  let F:Fin 2→Fin 2→zA d:=fun a b i =>
   if hij:i=j then ⟨a.1,by subst hij;omega⟩
   else if hik:i=k then ⟨b.1,by subst hik;omega⟩
   else ⟨0,l i⟩
  have be:g.1 (F 0 0) (F 0 0)*g.1 (F 1 1) (F 1 1) =g.1 (F 0 1) (F 0 1)*g.1 (F 1 0) (F 1 0):=by
   simp only[g7,sA3,qM,zE];have hm:∀ a b:CC,z*a*(z*b)=z*z*(a*b):=fun _ _=>by ring
   rw[hm,hm,←pM,←pM];refine kA _ (pC rfl fun C _ => ?_)
   by_cases gj:C=B1
   · subst gj;have gu:∀(i:C.1),i.1≠k:=fun i e=>D1 (E.2.1 C.2 B2.2 (kN3 hBne)) (e▸i.2) (K1 K).2
     rw[show (fun i:C.1=>F 0 0 i.1)=fun i:C.1=>F 0 1 i.1 from funext fun i=>by simp[F,gu i],
      show (fun i:C.1=>F 1 1 i.1)=fun i:C.1=>F 1 0 i.1 from funext fun i=>by simp[F,gu i]]
   · have gr:∀(i:C.1),i.1≠j:=fun i e=>D1 (E.2.1 C.2 B1.2 (kN3 gj)) (e▸i.2) (K1 hj).2
     have h0:(fun i:C.1=>F 0 0 i.1)=fun i:C.1=>F 1 0 i.1:=funext fun i=>by simp[F,gr i]
     have h1:(fun i:C.1=>F 1 1 i.1)=fun i:C.1=>F 0 1 i.1:=funext fun i=>by simp[F,gr i]
     rw[h0,h1,xC2]
  have fL(a b:Fin 2):J S (F a b) (F a b) =(if a=0 then 1 else -1)*(if b=0 then 1 else -1):=by
   simp only[J,zD];rw[←mQ _ _ (mU j), ←mQ _ _ (wE ⟨f5.symm,mU k⟩),pO fun i H=>by
     have hik:=nM H;have hij:=nM (oM H)
     by_cases hs:i∈S<;>simp[F,hij,hik,hs,Z,az],xO]
   simp only[iP (K1 hj).1,iP (K1 K).1,F,↓reduceDIte,dN f5.symm,Z,az,dE]
   fin_cases a<;>fin_cases b<;>simp
  have cf:g.1=_:=fQ;rw[cf,an] at be;simp only[dE,fL,←eP,nO,↓reduceIte,xO,mul_neg,gN] at be
  exact c0 be
 have aa:∀(B:mp.1),B.1∈mp.3 →∀ j∈B.1,∀ k∈B.1,j≠k→({j,k} : FS (Fin
  p))∉xN c5 :=
  fun B c7 j hj k K f5 hSm2=>by
   have eU:=(mp.5 B.1 c7).2;have N:({j,k} : FS (Fin p))⊆zH d:=fun i H=>by
    rcases N1 H with rfl|h
    · exact E.2.2▸wB ⟨B.1,B.2,hj⟩
    · rw[S1 h];exact E.2.2▸wB ⟨B.1,B.2,K⟩
   have hLG_mem:I•J {j,k}∈xC (zA d) (gM (qQ mp)):=by
    rw[←b1,d3];exact(bg l c5 _ N).mpr hSm2 (aA N)
   obtain⟨g,P,fQ⟩:=hLG_mem.2 (pi/4);change g∈(qQ mp:Set _) at P;rw[aW l mp] at P
   obtain⟨z,M,_,hM,g7⟩:=P;have gK:M B∈zQ d B.1:=by
    have:=hM B;simp only[zS,dT3 c7,↓reduceIte] at this
    split_ifs at this with ho<;>[exact this;exact this.1]
   let ab:zB d B.1→zA d:=fun u i=>if h:i∈B.1 then u ⟨i,h⟩ else ⟨0,l i⟩
   let c:CC:=z*∏ C∈uV.erase B,M C (fun i=>⟨0,l i.1⟩) (fun i=>⟨0,l i.1⟩)
   have fO u v:c*M B u v=g.1 (ab u) (ab v):=by
    simp only[g7,sA3,qM,zE,c];rw[←mQ _ _ (mU B)]
    have e(w:zB d B.1):(fun i:B.1=>ab w i.1)=w:=funext fun i=>dP i.2
    have r:∏ C∈uV.erase B,M C (fun i=>ab u i.1) (fun i=>ab v i.1) =∏ C∈uV.erase B,M C (fun i=>⟨0,l
     i.1⟩) (fun i=>⟨0,l i.1⟩) :=
     pC rfl fun C hC=>by
      have hn:∀ i:C.1,i.1∉B.1:=(fun i h=>D1 (E.2.1 C.2 B.2 (kN3 (nM hC))) i.2 h);simp[ab,hn]
    rw[e,e,r];ring
   have ea u:g.1 (ab u) (ab u)=Complex.exp (((pi/4:RR):CC)*I *((if (u ⟨j,hj⟩).1=0 then 1 else
    -1)*(if (u ⟨k,K⟩).1=0 then 1 else -1))):=by
    have cf:g.1=_:=fQ;rw[cf,an,dE];congr 2;simp only[J,zD]
    rw[←mQ _ _ (mU j), ←mQ _ _ (wE ⟨f5.symm,mU k⟩),pO fun i H=>by
      simp[nM H,nM (oM H)],xO]
    have h8:(u ⟨j,hj⟩).1<2:=eU j hj▸(u ⟨j,hj⟩).2;have h9:(u ⟨k,K⟩).1<2:=eU k K▸(u ⟨k,K⟩).2
    simp only[mN,mS,true_or,or_true,↓reduceIte,ab,hj,K,Z,az,dE];rcases(by
     omega:(u ⟨j,hj⟩).1=0∨(u ⟨j,hj⟩).1=1) with a|a <;> rcases(by
     omega:(u ⟨k,K⟩).1=0∨(u ⟨k,K⟩).1=1) with b|b<;>simp[a,b]
   have gP:c≠0:=fun g4=>Complex.exp_ne_zero _
    ((ea fun i=>⟨0,l i.1⟩).symm.trans ((fO (fun i=>⟨0,l i.1⟩) (fun i=>⟨0,l i.1⟩)).symm.trans (by
     simp[g4])))
   have f7:∀ a b,a≠b→M B a b=0:=fun a b h=>(yM ((fO a b).trans (by
    have cf:g.1=_:=fQ;rw[cf,an,dN2 _ fun e =>
     h (funext fun i=>by simpa[ab,i.2] using cF e i.1)]))).resolve_left gP
   let cB:zB d B.1→zB d B.1:=fun u i=>⟨1-(u i).1,by have:=eU i.1 i.2;omega⟩
   have dw u:g.1 (ab u) (ab u)*g.1 (ab (cB u)) (ab (cB u))=c*c:=by
    have gJ:zP d B.1 u (cB u)≠0:=pN3 fun i _=>by
     have:(u i).1<2:=eU i.1 i.2▸(u i).2;dsimp only[cB]
     rcases(by omega:(u i).1=0∨(u i).1=1) with h|h<;>simp[h]
    have h1:=kA (fun X=>c*c*X u (cB u)) gK.2
    simp only[mP3,tA] at h1;rw[sG (cB u) (fun w _ hw=>by rw[f7 w _ hw,xZ2]) (by simp),
     sG u (fun w _ hw=>by rw[f7 w u hw,zX]) (by simp)] at h1
    exact rX gJ (by rw[←fO u u,←fO (cB u) (cB u)];linear_combination h1)
   have eq:=(dw fun i=>⟨0,l i.1⟩).trans
    (dw fun i=>if i.1=j then ⟨1,by rw[eU i.1 i.2];omega⟩ else ⟨0,l i.1⟩).symm
   simp only[ea,←eP,cB,f5.symm,↓reduceIte,Nat.sub_zero,Nat.sub_self,nO,xO,mul_neg,gN] at eq
   exact c0 eq
 have eb:xN c5⊆xN mp:=fun S hSm2=>by
  obtain⟨go,gO⟩:=F1 hSm2;have N:=yP2 go;rcases gO with rfl|⟨C,f0,gn,f1⟩
  · simp[xN]
  · by_cases O:S.Nonempty
    · obtain⟨j,fR⟩:=O;obtain⟨B,c3,d2⟩:=yB (E.2.2▸N fR);have hSB:S⊆B:=fun k gv=>by
       obtain⟨B',fY,f6⟩:=yB (E.2.2▸N gv);by_cases gh:B'=B
       · exact gh▸f6
       · exact fE (aB N ⟨B,c3⟩ ⟨B',fY⟩ (fun h=>gh (kA Subtype.val h).symm) j (K2 ⟨fR,d2⟩) k (K2
          ⟨gv,f6⟩) hSm2)
      refine F2 ⟨go,oR ⟨B,c3,hSB,fun c6 => ?_⟩⟩
      have gi:B⊆C:=by
       obtain⟨gF,_⟩:=mp.5 B c6;intro x gd;by_cases gx:x=j
       · exact gx▸gn fR
       · obtain⟨y,gf,h4⟩:=eN3 (by
          rw[cD gd];omega:1<#(B.erase x)) j
         have h5:y≠x:=nM gf
         have d4:({j,x,y} : FS (Fin p))∈xN c5 :=cA (cm (F2 ⟨wP fun z hz=>by
           simp only[mN,mS] at hz
           rcases hz with rfl|rfl|rfl <;> exact E.2.2▸wB ⟨B,c3,by
             first | exact d2 | exact gd | exact oM gf⟩,
           oR ⟨B,c3,fun z hz=>by
            simp only[mN,mS] at hz;rcases hz with rfl|rfl|rfl
            · exact d2
            · exact gd
            · exact oM gf,
            fun _=>by rw[cN (by simp[nY gx,h4.symm]),cN (by simp[nY h5]),cS];exact⟨1,rfl⟩⟩⟩))
         rcases(F1 d4).2 with he|⟨C',fZ,fj,_⟩
         · simp at he
         · have gG:C'=C:=bK fun O =>
            D1 (c5.isPartition.2.1 fZ f0 O) (fj (by simp)) (gn fR)
           exact gG▸fj (by simp)
      by_cases gk:C∈c5.bilBlocks
      · exact f1 gk
      · obtain⟨gF,_⟩:=mp.5 B c6;obtain⟨k,ga,gW⟩:=eN3 (by omega:1<#B) j
        exact fE (aa ⟨B,c3⟩ c6 j d2 k ga gW.symm (F2 ⟨wP fun z hz=>by
          rcases N1 hz with rfl|h
          · exact E.2.2▸wB ⟨B,c3,d2⟩
          · rw[S1 h];exact E.2.2▸wB ⟨B,c3,ga⟩,
          oR ⟨C,f0,fun z hz=>by
           rcases N1 hz with rfl|h
           · exact gi d2
           · rw[S1 h];exact gi ga,
           fun h=>fE (gk h)⟩⟩))
    · rw[nP2.mp O];simp[xN]
 have f3:xN c5=xN mp :=sA2 eb (cm.trans cA)
 have f2:xN eC=xN mp :=sA2 (cA.trans eb) cm
 obtain⟨_,_,b0⟩:=cl d (dl mp);have fW:c5=mp:=(b0 c5 f3.symm).trans (b0 mp rfl).symm
 have fT:eC=mp:=(b0 eC f2.symm).trans (b0 mp rfl).symm;have c2:o=xP mp:=fT▸eA
 have er:xC (zA d) (gM (qQ mp)) =
  (xP mp:Set _):=by rw[←b1,d3,fW]
 have g5:finrank RR o =1+∑ B∈mp.1,zT d B (decide (B∈mp.3)):=by
  let Dom:=RR×((B:mp.1) → ax d B.1 (dm B))
  let Φ:Dom →ₗ[RR] MX (zA d) (zA d) CC :=
   {
    toFun:=fun q=>q.1•(I•1)+∑ B:mp.1,af B (q.2 B).1
    map_add':=fun q1 q2=>by
     change(q1.1+q2.1)•_+∑ B,af B ((q1.2 B).1+(q2.2 B).1)=_;simp only[add_smul,bo,sD];abel
    map_smul':=fun r q=>by
     change(r*q.1)•_+∑ B,af B (r•(q.2 B).1)=_;rw[←sS2,smul_add,Finset.smul_sum];congr 1
     exact sC rfl fun B _=>by change af B ((r:CC)•(q.2 B).1)=(r:CC)•af B (q.2 B).1;exact a6 B _ _}
  have g9:fJ Φ:=by
   refine(injective_iff_map_eq_zero Φ).mpr ?_
   rintro⟨r,f⟩ h0;have fr:=kA trace h0
   simp only[Φ,coe_mk,aH,trace_add,trace_smul,trace_one,Matrix.trace_sum,trace_zero,fun B=>dF l E B
    (f
    B).2.2.1,Finset.sum_const_zero,dZ,rS,qM] at fr
   have c4:(card (zA d):CC)≠0 :=Z2 (@card_ne_zero (zA d) _ ⟨fun i=>⟨0,l i⟩⟩)
   have gY:r=0:=ofReal_eq_zero.mp ((yM (by
    simpa[aX] using fr:(r:CC)*(I*card (zA d))=0)).resolve_right
    (mN3 iZ c4))
   subst gY;simp only[Φ,coe_mk,aH,zS2,zR] at h0;have gT:∀ B:mp.1,f B=0:=fun B=>sX (by
    let e:=aN l E.2.1 (au l E);let u0:(C:mp.1)→zB d C.1:=fun C i=>⟨0,l i.1⟩
    have f4(u v:zB d B.1):(f B).1 u v+(if u=v then ∑ C∈uV.erase B,(f C).1 (u0 C) (u0 C) else
     0) =0:=by
     have:=cF (cF h0 (e.symm (update u0 B u))) (e.symm (update u0 B v))
     simp only[uA,zA2,af,zE] at this
     have gc(w:zB d B.1) (C:mp.1):(fun i:C.1=>e.symm (update u0 B w) i.1)=update u0 B w
      C:=cF (aS e _) C
     simp_rw[gc] at this;rw[←aQ _ _ (mU B)] at this
     have eg:(∏ C:mp.1,(if h:C=B then h▸(f B).1 else 1)
      (update u0 B u C) (update u0 B v C))=(f B).1 u v:=by
      rw[←mQ _ _ (mU B),dP rfl,uS,uS,pO fun C hC=>by
        have O:=nM hC;rw[dN O,uN O,uN O,oE],xO]
     have ek:∀ C∈uV.erase B,(∏ D:mp.1,(if h:D=C then h▸(f C).1 else 1) (update u0 B u D)
      (update u0 B v D)) =
      if u=v then (f C).1 (u0 C) (u0 C) else 0:=fun C hC=>by
      have d0:=nM hC
      rw[←mQ _ _ (mU C),dP rfl,uN d0,uN d0, ←mQ _ _ (wE ⟨d0.symm,mU B⟩),dN d0.symm,uS,uS,
       pO fun D hD=>by
        have gl:=nM hD;have gI:=nM (oM hD);rw[dN gI,uN gl,uN gl,oE],xO]
      by_cases fz:u=v;· subst fz;simp[one_apply_eq]
      · simp[fz,oN fz]
     rw[eg,sC rfl ek] at this
     by_cases fz:u=v<;>simpa[fz] using this
    set c:=∑ C∈uV.erase B,(f C).1 (u0 C) (u0 C);have g4:c=0:=by
     have f9:∑ u:zB d B.1,((f B).1 u u+c)=0 :=sZ fun u _=>by simpa using f4 u u
     rw[sD,show ∑ u,(f B).1 u u=(f B).1.trace from rfl,(f B).2.2.1,zR,sK3,cU,nU] at f9
     have O:(card (zB d B.1):CC)≠0 :=Z2 (@card_ne_zero (zB d B.1) _ ⟨fun i=>⟨0,l i.1⟩⟩)
     exact rL3 (yM f9) O
    ext u v;simpa[g4] using f4 u v)
   exact pE2 rfl (funext gT)
  have eB:range Φ=o:=by
   apply lT
   · rintro _ ⟨⟨r,f⟩,rfl⟩
     exact o.add_mem (mem_sup_left (Submodule.smul_mem _ r (mem_span_singleton_self _))) (o.sum_mem
      fun B _ =>
       uR (iM B ⟨(f B).1,(f B).2,rfl⟩))
   · refine sup_le ?_ (iSup_le fun B => ?_)
     · rw[sL2];exact⟨((1:RR),0),by
        simp only[Φ,coe_mk,aH,oS,Pi.zero_apply,Submodule.coe_zero];rw[sZ fun C _=>xE fun x y =>
         pY (mU C) (by simp),dZ]⟩
     · rintro _ ⟨X,hX,rfl⟩;refine⟨(0,update 0 B ⟨X,hX⟩),?_⟩
       simp only[Φ,coe_mk,aH,zS2,zR];rw[sG B]
       · simp
       · intro C _ d0;simp only[uN d0,Pi.zero_apply,Submodule.coe_zero]
         ext x y;exact pY (mU C) (by simp)
       · intro hc;exact fE (hc (mU _))
  have d1:finrank RR Dom=finrank RR o:=by rw[←eB];exact(LinearEquiv.ofInjective Φ g9).finrank_eq
  rw[←d1,finrank_prod,finrank_self,finrank_pi_fintype];congr 1;simp_rw[fun B:mp.1=>dQ l (a2 B)]
  exact Finset.sum_coe_sort mp.1 (fun B=>zT d B (decide (B∈mp.3)))
 exact⟨er,c2,c2▸g5⟩
/-- Classification of connected compact overgroups. -/
theorem connected_overgroup_classification {p : ℕ} {d : Fin p → ℕ} (hp : 1 ≤ p)
    (hd : ∀ i, 1 ≤ d i) :
    (∀ mp : MarkedPartition d,
      IsCompactOvergroup d (connectedOvergroup mp) ∧
      IsPathConnected
        (connectedOvergroup mp : Set (GeneralLinearGroup (TensorIdx d) ℂ)) ∧
      IsConnected
        (connectedOvergroup mp : Set (GeneralLinearGroup (TensorIdx d) ℂ)) ∧
      matrixLieAlg (TensorIdx d) (glMatrixSet (connectedOvergroup mp)) =
        (markedPartitionLieAlg mp : Set _) ∧
      Module.finrank ℝ (markedPartitionLieAlg mp) =
        1 + ∑ B ∈ mp.blocks, blockLieDim d B (decide (B ∈ mp.bilBlocks))) ∧
    (∀ G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ),
      IsCompactOvergroup d G →
      IsConnected (G : Set (GeneralLinearGroup (TensorIdx d) ℂ)) →
      ∃! mp : MarkedPartition d, G = connectedOvergroup mp) ∧
    (∀ mp₁ mp₂ : MarkedPartition d,
      connectedOvergroup mp₁ ≤ connectedOvergroup mp₂ ↔
        markedPartitionFamily mp₁ ⊆ markedPartitionFamily mp₂) := by
 have w(mp:zN d):zG d (qQ mp) /\PC (qQ
  mp:Set (MG (zA d) CC)) /\IC (qQ mp:Set (MG (zA d) CC))
  /\xC
  (zA d) (gM (qQ mp)) =(xP mp:Set _) /\finrank RR
  (xP mp) =1+∑ B∈mp.1,zT d B (decide (B∈mp.3)):=by
  obtain⟨b2,q⟩:=b3 hd mp;obtain⟨aB,_,ad⟩:=ct hd mp;exact⟨q,b2,b2.isConnected,aB,ad⟩
 have v:∀{G:SG (MG (zA d) CC)},IC (G:Set (MG (zA d) CC)) -> xG
  G=(G:Set _):=fun{G} hconn =>
  Set.Subset.antisymm (connectedComponentIn_subset _ _)
   (hconn.isPreconnected.subset_connectedComponentIn G.one_mem (Set.Subset.refl _))
 have E:∀ mp₁ mp₂:zN d,qQ mp₁<=qQ mp₂ ↔
   xN mp₁⊆xN mp₂:=fun mp₁ mp₂=>by
  obtain⟨Y,_,ba,c0,_⟩:=w mp₁;obtain⟨Z,_,bb,c1,_⟩:=w mp₂
  have X:=(df Y.1 (automatic_unitarity hd Y).1 Z.1 (automatic_unitarity hd Z).1).1
  rw[v ba,v bb,c0,c1] at X
  change(qQ mp₁:Set (MG (zA d) CC)) ⊆(qQ mp₂:Set (MG
   (zA d) CC))↔_
  rw[X];refine⟨fun K S u => ?_,fun K => ?_⟩
  · have b1:=yP2 (F1 u).1;rw[<-bg hd mp₂ S b1];exact((bg hd mp₁ S b1).mpr u).trans K
  · change xP mp₁<=xP mp₂
    exact iSup₂_le fun S u=>le_biSup (fun T=>xM d T) (K u)
 refine⟨w,fun G q hconn => ?_,E⟩
 have N:=(automatic_unitarity hd q).1
 have u:bJ (zA d) (gM G) :={
   isClosed:=(q.1.image uC2).isClosed
   subset_unitary:=fun _ ⟨g,hg,e⟩=>e▸N g hg
   one_mem:=⟨1,G.one_mem,rfl⟩
   mul_mem:=fun⟨g1,h1,e1⟩ ⟨g2,h2,e2⟩ =>⟨g1*g2,G.mul_mem h1 h2,by dsimp only at e1 e2 ⊢;rw[uW,e1,e2]⟩
   inv_mem:=fun⟨g,hg,e⟩=>⟨g⁻¹,G.inv_mem hg,by
    subst e;exact uI2 (show g.1ᴴ*g.1=1 from J1 (N g hg))⟩}
 obtain⟨L,F,a2,a1,_⟩:=bU u;have be:I•(1:MX (zA d) (zA d) CC)∈L:=by
  rw[<-sK2,F];refine⟨by simp[conjTranspose_smul],fun t => ?_⟩
  have an:exp ((t:CC)•(I•(1:MX (zA d) (zA d) CC))) =Complex.exp ((t:CC)*I)•1:=by
   have bt:((t:CC)•(I•(1:MX (zA d) (zA d) CC))) =
    diagonal fun _=>(t:CC)*I:=by ext a b;by_cases h:a=b<;>simp[h]
   rw[bt,xD];ext a b;by_cases h:a=b
   · subst h;simp only[dE,sA3,oE,qM,xO,cX2];exact map_exp (Pi.evalRingHom _ a) (cY a) _
   · simp[h,diagonal_apply_ne]
  let P:Fin p:=⟨0,hp⟩
  let U:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC:=fun i =>if i=P then Complex.exp ((t:CC)*I)•1 else 1
  have o i:U i∈UG (Fin (d i)) CC:=by
   dsimp[U];split_ifs
   · exact aU (nI t) (qO _)
   · exact qO _
  have O:zD U=Complex.exp ((t:CC)*I)•1:=by
   rw[<-tensorProd_one d];ext x y;simp only[zD,sA3,qM,U];rw[<-mQ _ _ (mU P), <-mQ _ _ (mU
    P)]
   simp only[↓reduceIte,sA3,qM,aX];congr 2;exact pC rfl fun i r=>by rw[iN (nM r)]
  have H:ay (bv o)∈zF d :=⟨U,o,rfl⟩;exact⟨ay (bv o),q.2 H,O.trans an.symm⟩
 have aa:∀ j:Fin p,aF d j⊆(L:Set _):=by
  rintro j _ ⟨A,b0,_,rfl⟩;rw[F];refine⟨by
   ext x y;simp only[cT,nA2,ag,zD];rw[<-mQ _ _ (mU j), <-mQ _ _ (mU j),star_mul,rD,map_prod]
   simp only[↓reduceDIte]
   have:(starRingEnd CC) (A (y j) (x j)) = -A (x j) (y j) :=cF (cF b0 (x j)) (y j)
   rw[this,mul_neg,xC2];congr 2
   exact pC rfl fun i r=>by rw[dN (nM r)];simp[mA2,eq_comm],fun t => ?_⟩
  let U:∀ i:Fin p,MX (Fin (d i)) (Fin (d i)) CC:=fun i =>if h:i=j then h▸exp ((t:CC)•A) else 1
  have o i:U i∈UG (Fin (d i)) CC:=by
   dsimp[U];split_ifs with h
   · subst h;exact a3 (aK b0 t)
   · exact qO _
  have O:exp ((t:CC)•ag j A)=zD U:=by
   let l:MX (Fin (d j)) (Fin (d j)) CC →ₐ[CC] MX (zA d) (zA d) CC :=
    {
     toFun:=ag j
     map_one':=by
      refine(kA zD (funext fun i => ?_)).trans (tensorProd_one d)
      by_cases h:i=j;· subst h;simp
      · exact dN h
     map_mul':=fun B C=>by
      simp only[ag,tensorProd_mul];congr 1;funext i;by_cases h:i=j
      · subst h;simp
      · simp[h]
     map_zero':=by ext x y;exact pY (mU j) (by simp)
     map_add':=fun B C=>by
      ext x y;simp only[ag,zD,aA2];rw[<-mQ _ _ (mU j), <-mQ _ _ (mU j), <-mQ _ _ (mU j)]
      have hp:∀ M,∏ i∈uV.erase j,(if h:i=j then h▸M else (1:MX _ _ CC)) (x i) (y i) =∏ i∈uV.erase
       j,(1:MX _ _ CC) (x i) (y i):=fun _ =>
       pC rfl fun i r=>by rw[dN (nM r)]
      simp only[↓reduceDIte,aA2,hp,dX]
     commutes':=fun c=>by
      rw[aM,aM,<-tensorProd_one d];ext x y;simp only[ag,zD,sA3,qM]
      rw[<-mQ _ _ (mU j), <-mQ _ _ (mU j)];simp only[↓reduceDIte,sA3,qM,aX]
      congr 2;exact pC rfl fun i r=>by simp[nM r]}
   have hc:CN l:=cP fun x=>cP fun y=>by
    change CN fun A=>∏ i:Fin p,(if h:i=j then h▸A else (1:MX (Fin (d i)) (Fin (d i)) CC)) (x i) (y
     i)
    exact fP uV fun i _=>by
     by_cases h:i=j
     · subst h;have z:(fun A:MX (Fin (d i)) (Fin (d i)) CC =>
        (if h:i=i then h▸A else 1) (x i) (y i))=fun A=>A (x i) (y i) :=
        funext fun _=>by rw[dP rfl]
       rw[z];exact(cY (y i)).comp (cY (x i))
     · simp only[dN h];exact cK
   have he:exp (l ((t:CC)•A))=l (exp ((t:CC)•A)) :=(dH l hc ((t:CC)•A)).symm
   exact(kA exp (map_smul l (t:CC) A).symm).trans he
  have H:ay (bv o)∈zF d :=⟨U,o,rfl⟩;exact⟨ay (bv o),q.2 H,O.symm⟩
 obtain⟨mp,c2,_⟩:=bV hd L a2 be aa a1;have W:G=qQ mp:=by
  obtain⟨V,_,ac,aA,_⟩:=w mp
  have z:=(df q.1 N V.1 (automatic_unitarity hd V).1).2.mpr (by rw[<-F,c2,aA]);rw[v hconn,v ac] at z
  exact sL z
 refine⟨mp,W,fun D J => ?_⟩
 rw[W] at J
 have ab:xN D=xN mp :=sA2 ((E D mp).mp J.symm.le) ((E mp D).mp
  J.le)
 obtain⟨c3,h0,hu⟩:=cl d (dl mp);exact(hu D ab.symm).trans (hu mp rfl).symm
private noncomputable def ah {p} {d : Fin p → ℕ} {mp : zN d}
 (B : mp.1) :SM RR (MX (zA d) (zA d) CC) :=
 (ax d B.1 (decide (B.1∈mp.3))).map ({
   toFun:=af B
   map_add':=bo B
   map_smul':=fun(r:RR) X=>a6 B (r:CC) X} :
   MX (zB d B.1) (zB d B.1) CC →ₗ[RR] MX (zA d) (zA d) CC)
private lemma bp {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i)
 {mp : zN d} {B C : mp.1} {X Y : MX (zA d) (zA d) CC}
 (l : X ∈ ah B) (o : Y ∈ ah C) :
 (B=C→X*Y-Y*X∈ah B)∧(B≠C→X*Y-Y*X=0):=by
 obtain⟨U,c,rfl⟩:=l;obtain⟨V,e,rfl⟩:=o;refine⟨fun h => ?_,fun h=>by
  change af B U*af C V-af C V*af B U=0;rw[b4 a mp.2 h,bS2]⟩
 subst h;refine⟨U*V-V*U,dU c e,?_⟩
 change af B (U*V-V*U)=af B U*af B V-af B V*af B U
 rw[bE2,←oN2 CC (V*U),bo,a6,bM a mp.2,bM a mp.2,oN2,←bE2]
private noncomputable def bi {p : ℕ} (d : Fin p → ℕ) (S : FS (Fin p)) : MX (zA d) (zA
 d) CC →ₗ[RR] MX (zA d) (zA d) CC where
 toFun:=av S
 map_add':=fun a b=>by simpa[add_comm] using cn S (uV:FS Bool) (fun t=>if t then a else b)
 map_smul':=fun r X=>by
  suffices ∀ l,ap S l (r•X)=r•ap S l X from this _
  intro l;induction l with
  | nil=>rfl
  | cons j l ih =>
   have c(Y:MX (zA d) (zA d) CC):xH j (r•Y)=r•xH j Y:=bx j
    (r:CC) Y
   by_cases h:j∈S<;>simp only[ap,h,↓reduceIte,ih,c,smul_sub]
private lemma dW {p} {d : Fin p → ℕ} (c : ∀ i, 1 ≤ d i) {mp : zN d} (B : mp.1) :
 ah B = ⨆ S∈(xN mp).filter (fun S=>S.Nonempty∧S⊆B.1),
   xM d S:=by
 have A:=mp.2;obtain⟨_,J,_⟩:=ct c mp
 let FB:=fun C:mp.1=>(xN mp).filter fun S=>S.Nonempty∧S⊆C.1
 let R:=fun C:mp.1=>⨆ S∈FB C,xM d S
 have G:I•(1:MX (zA d) (zA d) CC)∈iT d ∅ :=(tensorProd_one d)▸bf c _ (fun _=>jO)
   (by simp) (fun _ _=>rfl)
 have E:∀(F:FS (FS (Fin p))) W,W∈(⨆ S∈F,xM d S) → W=∑ S∈F,av S W:=fun F W hW =>
  iSup_induction (fun T=>⨆ (_:T∈F),xM d T) (motive:=fun Z=>Z=∑ S∈F,av S Z) hW
   (fun T Z hZ=>by
    by_cases o:T∈F
    · rw[iSup_pos o] at hZ;rw[sG T (fun S _ h=>by rw[aR hZ,iN h]) (fun h=>xJ o h),aR hZ,iP rfl]
    · rw[iSup_neg o,sB] at hZ;subst hZ;exact(sZ fun S _=>(bi d S).map_zero).symm)
   (sZ fun S _=>(bi d S).map_zero).symm
   (fun a b ha hb=>by
    rw[show (∑ S∈F,av S (a+b))=∑ S∈F,(av S a+av S b) from sC rfl fun S _=>(bi d S).map_add a
     b,sD,←ha,←hb])
 have U:∀ j (Z:MX (zA d) (zA d) CC),(xH j Z).trace=Z.trace:=fun j Z=>by
  let eq:Fin (d j)×(∀ i : {i:Fin p // i≠j},Fin (d i.1))≃zA d :=
   ⟨fun q i=>if h:i=j then h▸q.1 else q.2 ⟨i,h⟩,fun x=>(x j,fun i=>x i.1),fun⟨a,r⟩=>pE2 (dP rfl)
    (funext fun i=>dN i.2),
    fun x=>funext fun i=>by
     by_cases h:i=j;· subst h;exact dP rfl
     · exact dN h⟩
  have hu a r b:update (eq (a,r)) j b=eq (b,r):=funext fun i=>by
    by_cases h:i=j;· subst h;simp[eq]
    · simp[eq,h]
  simp only[trace,dG2,xH,↓reduceIte,←eq.sum_comp,uT,hu]
  have u r:∑ _a:Fin (d j),(d j:CC)⁻¹*∑ b,Z (eq (b,r)) (eq (b,r)) =∑ a:Fin (d j),Z (eq (a,r)) (eq
   (a,r)):=by
   rw[sK3,cU,kF,nU,←aX,mI3 (Z2 (by have:=c j;omega)),oX]
  exact sC3.trans ((sC rfl fun r _=>u r).trans sC3)
 have y(C:mp.1):ah C≤R C:=by
  rintro _ ⟨X,M,rfl⟩
  have N:af C X∈xP mp :=J▸uR (le_iSup (fun D:mp.1=>ah D) C ⟨X,M,rfl⟩)
  have a1 S:av S (af C X) ∈(if S∈xN mp then xM d S else
   ⊥):=iSup_induction (fun T=>⨆ (_:T∈xN mp),xM d T)
    (motive:=fun Z=>(bi d S) Z∈_) N
    (fun T Z hZ=>by
     by_cases o:T∈xN mp
     · rw[iSup_pos o] at hZ;change av S Z∈_;rw[aR hZ];by_cases e:S=T;· subst e;simp[o,hZ]
       · simp[e]
     · rw[iSup_neg o,sB] at hZ;simp[hZ])
    (by simp) (fun _ _ a b=>by rw[map_add];exact add_mem a b)
  change af C X∈R C;rw[E _ _ N];refine Submodule.sum_mem _ fun S hSm => ?_
  by_cases u:av S (af C X)=0;· rw[u];exact zero_mem _
  have K:av S (af C X)∈iT d S:=by have:=a1 S;rwa [iP hSm] at this
  have aa:S⊆C.1:=fun j aA=>bK fun an=>u (by
   suffices ∀ l,(j∈l → ap S l (af C X)=0) ∧(j∉l → xH j (ap S l (af C X)) =ap S l (af C
    X)) from (this _).1 ((mem_sort (· ≤ ·)).mpr (mU j))
   intro l;induction l with
   | nil=>exact⟨by simp,fun _=>ff c A C an X⟩
   | cons k l ih =>
    refine⟨fun h=>(List.mem_cons.mp h).elim (fun e=>by
     subst e;dsimp only[ap]
     by_cases v:j∈l<;>[simp[ih.1 v,a9];simp[aA,ih.2 v]])
     (fun ht=>by simp[ap,ih.1 ht,a9]),fun h => ?_⟩
    have v:j∉l:=(fun q=>h (List.mem_cons_of_mem k q));dsimp only[ap];split_ifs
    · rw[bE2,←oN2 CC (xH k _),ci,bx,bw j k,ih.2 v,oN2]
    · rw[bw j k,ih.2 v])
  have aB:S.Nonempty:=nonempty_iff_ne_empty.mpr fun he=>u (by
   subst he;have a2:(I•(1:MX (zA d) (zA d) CC))≠0:=fun e =>
    iZ (by simpa using cF (cF e fun i=>⟨0,c i⟩) fun i=>⟨0,c i⟩)
   have b0:av ∅ (af C X) ∈span RR {I•(1:MX (zA d) (zA d) CC)} :=bL c (fun _ h=>by
      obtain⟨r,rfl⟩:=mem_span_singleton.mp h;simp[conjTranspose_smul])
     (fun _ _ _ _ h=>by obtain⟨r,rfl⟩:=mem_span_singleton.mp h;simp)
     (qB _) G a2 (mem_span_singleton_self _) K
   obtain⟨r,O⟩:=mem_span_singleton.mp b0;have z:(av ∅ (af C X)).trace=0:=by
    suffices ∀ l,(ap ∅ l (af C X)).trace=(af C X).trace from (this _).trans (dF c A C M.2.1)
    intro l;induction l with
    | nil=>rfl
    | cons j l ih=>simp[ap,U,ih]
   rw[←O] at z;simp only[trace_smul,trace_one,rS,qM] at z
   have ad:(card (zA d):CC)≠0 :=Z2 (@card_ne_zero _ _ ⟨fun i=>⟨0,c i⟩⟩)
   rw[←O,ofReal_eq_zero.mp (rR3 (yM z) (mN3 iZ ad)),zS2])
  exact le_biSup (fun T=>xM d T) (F2 ⟨hSm,aB,aa⟩) K
 refine lT (y B) fun Y hYR => ?_
 have ab:Y∈span RR {I•1}⊔⨆ C,ah (mp:=mp) C :=J.symm▸(show Y∈xP mp from (iSup₂_le
  fun S hS =>le_biSup (fun T=>xM d T) (F1 hS).1) hYR)
 obtain⟨w,P,q,hq,ac⟩:=mem_sup.mp ((show _≤ah B ⊔(span RR {I•1}⊔⨆ C∈uV.erase B,R C) from
  sup_le (le_sup_of_le_right lS) (iSup_le fun C=>by
   by_cases h:C=B;· exact h▸lS
   · exact(y C).trans (le_sup_of_le_right (le_sup_of_le_right (le_biSup R (wE ⟨h,mU C⟩)))))) ab)
 refine(yZ3 ((E _ _ (sub_mem hYR (y B P))).trans (sZ fun S hSB => ?_)))▸P
 obtain⟨_,H,V⟩:=F1 hSB;rw[show Y-w=q by rw[←ac];abel]
 exact(show span RR {I•1}⊔⨆ C∈uV.erase B,R C ≤ ker (bi d S) from sup_le ((sL2 _ _).mpr ((aR G).trans
  (iN H.ne_empty))) (iSup₂_le fun C hC=>iSup₂_le fun T hTC Z hZT=>(aR hZT).trans (iN fun
  e=>let⟨j,hj⟩:=H;D1 (A.2.1 B.2 C.2 (kN3 (nM hC).symm)) (V hj) ((F1 (e▸hTC)).2.2 hj)))) hq
private lemma bN {p} {d : Fin p → ℕ} (w : ∀ i, 1 ≤ d i) {mp : zN d} (B : mp.1) :
 (∃ X∈ah B,∃ Y∈ah B,X*Y-Y*X≠0) ∧ (∀ X∈ah B,∀ Y∈ah B,X*Y-Y*X∈ah B) ∧ (∀ I:SM RR (MX (zA d)
 (zA d) CC), I≤ah B→I≠⊥ → (∀ X∈ah B,∀ Y∈I,X*Y-Y*X∈I) →
  I=ah B):=by
 have P:=mp.2;have eB:∀ X∈ah B,∀ Y∈ah B,X*Y-Y*X∈ah B :=fun X hX Y hY=>(bp w hX hY).1 rfl
 let FB:=(xN mp).filter fun S=>S.Nonempty∧S⊆B.1
 have ac:ah B=⨆ S∈FB,xM d S :=dW w B;have bb:∀ X∈ah B,Xᴴ = -X:=fun X hX=>by
  let K:SM RR (MX (zA d) (zA d) CC) :=
   {
    carrier:={Y | Yᴴ = -Y},zero_mem':=by simp,
    add_mem':=fun{a b} ha hb=>by change(a+b)ᴴ=_;rw[jA,ha,hb,gD],
    smul_mem':=fun(r:RR) Y ha=>by change(r•Y)ᴴ=_;rw[jS,sV,ha,gS]}
  have eU:(⨆ S∈FB,xM d S)≤K:=iSup₂_le fun S _ _ hY=>hY.1
  exact eU (ac▸hX)
 have V:∀(C:mp.1),∀ j∈C.1,aF d j⊆(ah C:Set _):=fun C j hj=>by
  have bt:j∈zH d:=P.2.2▸wB ⟨C.1,C.2,hj⟩
  have eC:({j} : FS (Fin p))∈(xN mp).filter (fun S=>S.Nonempty∧S⊆C.1):=F2
   ⟨F2 ⟨wP (sU3 bt),oR ⟨C.1,C.2,sU3 hj,fun _=>⟨0,by simp⟩⟩⟩,Finset.singleton_nonempty j,sU3 hj⟩
  rintro _ ⟨A,c0,be,rfl⟩;have c7:ag j A∈iT d {j}:=by
   have z:ag j A=I•zD (fun i=>if h:i=j then h▸(-I•A) else 1):=by
    ext x y;simp only[ag,zD,sA3,qM];rw[←mQ _ _ (mU j), ←mQ _ _ (mU j),dP rfl,dP rfl,←aX]
    simp only[sA3,qM,←aX,Complex.I_mul_I,gN,oX,mul_neg];congr 1;exact pC rfl fun i v=>by simp[nM v]
   rw[z];exact bf w _ (fun i=>by
     by_cases h:i=j;· subst h;simp[conjTranspose_smul,c0]
     · simp[h])
    (fun i v=>by rw[S1 v];simp[be])
    (fun i v=>dN (by simpa using v))
  rw[dW w C];exact iM {j} (iM eC c7)
 have aa:∀ j∉B.1,∀ G∈aF d j,∀ X∈ah B,G*X-X*G=0:=by
  rintro j hj _ ⟨A,c0,be,rfl⟩ X hX;by_cases bt:j∈zH d
  · obtain⟨C,eg,d3⟩:=yB (P.2.2▸bt)
    exact(bp w (V ⟨C,eg⟩ j d3 ⟨A,c0,be,rfl⟩) hX).2 fun z=>hj ((kA Subtype.val z)▸d3)
  · have h1:d j=1:=by
     simp only[zH,mF,mU,tA2] at bt
     have:=w j;omega
    have ef:A=0:=xE fun a b=>by
     have:a=b:=fX (by omega);subst this
     have hu:(uV:FS (Fin (d j)))={a}:=fE2 fun c =>by simp[fX2];omega
     simpa[trace,hu] using be
    have O:ag j A=0:=by ext x y;exact pY (mU j) (by simp[ef])
    simp[O]
 have b1:∃ X∈ah B,∃ Y∈ah B,X*Y-Y*X≠0:=by
  obtain⟨j,hj⟩:=P.1 B.1 B.2
  have f4:2≤d j:=(F1 (show j∈zH d from P.2.2▸wB ⟨B.1,B.2,hj⟩)).2
  let u:Fin (d j):=⟨0,by omega⟩;let q:Fin (d j):=⟨1,by omega⟩;have N:u≠q:=by simp[u,q,fX2]
  refine⟨_,V B j hj ((aO j u q).2.1 N),
   _,V B j hj ((aO j u q).2.2 N),fun O => ?_⟩
  have hc:ag j (al u q)*ag j (aj u q) - ag j (aj u q)*ag j (al u q) =
   ag j (al u q*aj u q-aj u q*al u q):=by
   ext x y;rw[aJ]
   have f2:ag j (al u q*aj u q-aj u q*al u q) x y =(∑ k,(al u q (x j) k*aj u q k (y j)-aj u q (x j)
    k*al u q k (y j))) *
    ∏ i∈uV.erase j,(1:MX _ _ CC) (x i) (y i):=by
    simp only[ag,zD];rw[←mQ _ _ (mU j),dP rfl];congr 1
    · simp[Matrix.sub_apply,mP3,sum_sub_distrib]
    · exact pC rfl fun i v=>by rw[dN (nM v)]
   rw[f2,uF];refine sC rfl fun k _ => ?_
   have e:∀ a b:zA d,(a j=k → ag j (aj u q) a b =aj u q k (b j)*∏ i∈uV.erase j,(1:MX _ _ CC)
    (a i) (b i)) :=
    fun a b H=>by
     simp only[ag,zD];rw[←mQ _ _ (mU j),dP rfl,H]
     congr 1;exact pC rfl fun i v=>by simp[nM v]
   have p1:=e (update x j k) y (by simp);have p2:ag j (aj u q) x (update y j k) =
    aj u q (x j) k*∏ i∈uV.erase j,(1:MX _ _ CC) (x i) (y i):=by
    simp only[ag,zD];rw[←mQ _ _ (mU j),dP rfl,uS]
    congr 1;exact pC rfl fun i v=>by rw[dN (nM v),uN (nM v)]
   have p3:(∏ i∈uV.erase j,(1:MX _ _ CC) (update x j k i) (y i)) =∏ i∈uV.erase j,(1:MX _ _ CC) (x i)
    (y i) :=
    pC rfl fun i v=>by rw[uN (nM v)]
   rw[p1,p3,p2];ring
  let x0:zA d:=fun i=>⟨0,w i⟩
  have E:=cF (cF (hc.symm.trans O) x0) x0;simp only[ag,zD,zA2] at E
  rw[←mQ _ _ (mU j),dP rfl,pO fun i v=>by simp[nM v],xO] at E
  have eb:x0 j=u:=rfl;rw[eb] at E;simp only[bA3,mP3,al,aj,sA3,aA2,sG2,qM] at E
  rw[sG q (fun k _ H=>by simp[nY H,N.symm]) (by simp),
   sG q (fun k _ H=>by simp[nY H,N.symm]) (by simp)] at E
  simp only[and_self,N.symm,false_and,↓reduceIte] at E;exact iZ (by linear_combination -E/2)
 refine⟨b1,eB,fun I hIB hIne hIid=>lT hIB ?_⟩
 have a2:∀ j,∀ G∈aF d j,∀ Y∈I,G*Y-Y*G∈I:=fun j G hG Y hY=>by
  by_cases hj:j∈B.1
  · exact hIid G (V B j hj hG) Y hY
  · rw[aa j hj G hG Y (hIB hY)];exact I.zero_mem
 have ad:∀ Y∈I,Yᴴ = -Y:=fun Y hY=>bb Y (hIB hY)
 have F:∀{R S T:FS (Fin p)},R∈FB→S∈FB→T∈aY d R S →
  xM d S≤I→xM d T≤I:=fun{R S T} hR hS hT hSI=>by
  have cA:R⊆zH d:=yP2 (F1 (F1 hR).1).1;have cB:S⊆zH d:=yP2 (F1 (F1 hS).1).1
  have d0:T⊆zH d:=((bj.mp hT).1.trans (union_subset cA cB))
  obtain⟨X,ep,Y,eA,cm⟩:=dp w cA cB hT;have ek:X∈ah B:=by rw[ac];exact iM R (iM hR ep)
  have ea:=dn w ad a2 d0 (hIid X ek Y (hSI eA));exact fun Z hZ=>bL w ad a2 d0 ea.2 cm ea.1 hZ
 obtain⟨Y0,er,c6⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hIne;obtain⟨f,hf,ev⟩:=cg w ad a2 er
 obtain⟨S0,M,d1⟩:∃ S∈(zH d).powerset,f S≠0:=by
  by_contra h;exact c6 (ev▸sZ fun S hS =>
   nN3 fun hn=>h ⟨S,hS,hn⟩)
 have c3:=yP2 M
 have c2:xM d S0≤I:=fun Z hZ =>bL w ad a2 c3 (hf S0 M).2 d1 (hf S0 M).1 hZ
 have an:S0∈FB:=by
  have h1:=hIB (hf S0 M).1;have hp:av S0 (f S0)=f S0:=by rw[aR (hf S0 M).2,iP rfl]
  by_contra hn;have O:∀ W∈ah B,av S0 W=0:=fun W hW=>by
   rw[ac] at hW
   exact iSup_induction (fun T=>⨆ (_:T∈FB),xM d T) (motive:=fun U=>av S0 U=0) hW
    (fun T U hU=>by
     by_cases hT:T∈FB
     · rw[iSup_pos hT] at hU;rw[aR hU,iN fun z:S0=T=>hn (z▸hT)]
     · rw[iSup_neg hT,sB] at hU;subst hU;exact map_zero (bi d S0))
    (map_zero (bi d S0))
    (fun a b ha hb=>by change(bi d S0) (a+b)=0;rw[map_add];change av S0 a+av S0 b=0;rw[ha,hb,dZ])
  exact d1 (hp▸O _ h1)
 have J:∀{T:FS (Fin p)},T.Nonempty→T⊆B.1→(B.1∈mp.3→Odd #T) → T∈FB:=fun{T} cm hTB ho=>F2 ⟨F2
  ⟨wP fun i v=>P.2.2▸wB ⟨B.1,B.2,hTB v⟩,oR ⟨B.1,B.2,hTB,ho⟩⟩,cm,hTB⟩
 obtain⟨o,d2⟩:=(F1 an).2.1;have c1:=(F1 an).2.2;have b0:o∈B.1:=c1 d2
 have a1:xM d {o}≤I:=F an an (by simpa using bk (d:=d) (S:=S0) (T:=S0) (by simp[d2]))
  c2
 have aB:∀ k∈B.1,xM d {k}≤I:=fun k H=>by
  by_cases dw:k=o
  · exact dw▸a1
  · by_cases b2:B.1∈mp.3
    · obtain⟨h3,_⟩:=mp.5 B.1 b2;obtain⟨l,f5,e2⟩:∃ l∈B.1,l≠o∧l≠k:=by
       obtain⟨l,hl,f0⟩:=eN3 (show 1<#(B.1.erase o) by rw[cD b0];omega) k
       exact⟨l,oM hl,nM hl,f0⟩
      let T3:FS (Fin p):={o,k,l};have c4:T3∈FB:=J ⟨o,by simp[T3]⟩ (fun x D=>by
        simp only[T3,mN,mS] at D
        rcases D with rfl|rfl|rfl<;>assumption)
       fun _=>⟨1,by
        rw[cN (by simp[nY dw,nY e2.1]),cN (by simp[nY e2.2]),cS];rfl⟩
      have aA:o∈T3:=mH o _;have ba:k∈T3:=mJ2 (mH k _)
      have c5:xM d T3≤I:=F c4 (J ⟨o,mG o⟩ (sU3 b0) fun _=>⟨0,by simp⟩) (by
        have f3:symmDiff T3 {o}∪{o}=T3:=fE2 fun x=>by
         simp only[mW,mY,mS];by_cases h:x=o
         · subst h;exact⟨fun _=>aA,fun _=>oR rfl⟩
         · by_cases D:x∈T3<;>simp[h,D]
        have hb:=bk (d:=d) (S:=T3) (T:={o}) (j:=o) (K2 ⟨aA,mG o⟩)
        rwa [f3] at hb) a1
      exact F c4 c4 (by
       have hb:=bk (d:=d) (S:=T3) (T:=T3) (j:=k) (K2 ⟨ba,ba⟩)
       rwa [symmDiff_self,Finset.bot_eq_empty,Finset.empty_union] at hb) c5
    · have ab:({o,k} : FS (Fin p))∈FB:=J ⟨o,by simp⟩ (fun x D=>by
        simp only[mN,mS] at D
        rcases D with rfl|rfl<;>assumption)
       fun hb=>fE (b2 hb)
      have f1:xM d {o,k}≤I:=F ab (J ⟨o,by simp⟩ (sU3 b0) fun _=>⟨0,by simp⟩) (by
        have z:symmDiff ({o,k} : FS (Fin p)) {o}∪{o}={o,k}:=fE2 fun x=>by
         simp only[mW,mY,mN,mS];by_cases h:x=o;· simp[h]
         · by_cases d4:x=k;· subst d4;simp[h]
           · simp[h,d4]
        have hb:=bk (d:=d) (S:={o,k}) (T:={o}) (j:=o) (K2 ⟨mH _ _,mG o⟩)
        rwa [z] at hb) a1
      exact F ab ab (by
       have dm:k∈({o,k} : FS (Fin p)):=mJ2 (mG k)
       have hb:=bk (d:=d) (S:={o,k}) (T:={o,k}) (j:=k) (K2 ⟨dm,dm⟩)
       rwa [symmDiff_self,Finset.bot_eq_empty,Finset.empty_union] at hb) f1
 rw[ac];refine iSup₂_le fun T hTF => ?_
 obtain⟨k,cj⟩:=(F1 hTF).2.1;have cf:=(F1 hTF).2.2 cj;by_cases h1:T={k}
 · exact h1▸aB k cf
 · exact F hTF (J ⟨k,by simp⟩ (sU3 cf) fun _=>⟨0,by simp⟩) (by
     have z:symmDiff T {k}∪{k}=T:=fE2 fun x=>by
      simp only[mW,mY,mS];by_cases h:x=k;· subst h;simp[cj]
      · by_cases D:x∈T<;>simp[h,D]
     have hb:=bk (d:=d) (S:=T) (T:={k}) (j:=k) (K2 ⟨cj,mG k⟩)
     rwa [z] at hb) (aB k cf)
private lemma dY {q : ℕ} {m : Fin q → ℕ} (o : ∀ i, 1 ≤ m i) {Q : MX (zA m) (zA m) CC}
 (U : ∀ (j : Fin q) (A : MX (Fin (m j)) (Fin (m j)) CC), Aᴴ = -A → A.trace = 0 → Q * ag j A = ag j A
  * Q) :
 ∃ c:CC,Q=c•1:=by
 have N(j:Fin q) (x y:zA m):(x j≠y j→Q x y=0) ∧(∀ a b:Fin (m j),Q (update x j a) (update y j
  a) =Q (update x j b) (update y j b)):=by
  have K:∀ B:MX (Fin (m j)) (Fin (m j)) CC,ag j B∈aF m j →
   ∀ u v,(ag j B*Q-Q*ag j B) u v=0:=fun B ⟨A,hAc,hAt,hAe⟩ u v=>by
   have:B=A:=xE fun r s=>by
    have h:=cF (cF hAe (update (fun i=>⟨0,o i⟩) j r)) (update (fun i=>⟨0,o i⟩) j s)
    have P(C:MX (Fin (m j)) (Fin (m j)) CC):ag j C (update (fun i=>⟨0,o i⟩) j r) (update (fun
     i=>⟨0,o i⟩) j s)=C r s:=by
     simp only[ag,zD];rw[←mQ _ _ (mU j),dP rfl,pO fun i z=>by
       simp[dif_neg (nM z),uN (nM z)]];simp
    simpa only[P] using h
   rw[this,wZ3 (U j A hAc hAt).symm,zA2]
  refine⟨fun M => ?_,fun a b => ?_⟩
  · have l:=K _ (aO (d:=m) j (x j) (y j)).1 x y;rw[cd] at l;simp only[↓reduceIte,M,M.symm] at l
    exact(yM (by linear_combination l:(2*I)*Q x y=0)).resolve_left (mN3 tZ iZ)
  · by_cases w:a=b;· rw[w]
    have l:=K _ ((aO (d:=m) j a b).2.2 w) (update x j a) (update y j b)
    rw[aJ] at l;simp only[uS,uD] at l
    have W k:aj a b a k*Q (update x j k) (update y j b) - Q (update x j a) (update y j k)*aj a b k b
     =(if k=b then Q (update x j b) (update y j b) else 0) - (if k=a then Q (update x j a) (update y
     j a) else 0):=by
     by_cases H:k=a
     · subst H;simp[aj,w,nY w]
     · by_cases J:k=b
       · subst J;simp[aj,w,nY w]
       · simp[aj,H,J,nY H,nY J]
    simp only[W,sF2,sum_ite_eq',mU,↓reduceIte] at l;exact(yZ3 l).symm
 let E:zA m:=fun i=>⟨0,o i⟩
 refine⟨Q E E,xE fun x y => ?_⟩
 by_cases G:x=y
 · subst G;simp only[sA3,oE,qM,xO]
   suffices ∀ k:ℕ,(∀ i:Fin q,k ≤ i.1→x i=⟨0,o i⟩)→Q x x=Q E E from this q fun i z=>fE (z.not_gt i.2)
   intro k;induction k generalizing x with
   | zero=>intro D;congr 1<;>exact funext fun i=>D i (Nat.zero_le _)
   | succ k ih =>
    intro D;by_cases O:k<q
    · let j:Fin q:=⟨k,O⟩;have e:=(N j x x).2 (x j) ⟨0,o j⟩;rw[uQ] at e
      exact e.trans (ih _ fun i z=>by
       by_cases F:i=j;· subst F;simp
       · rw[uN F];exact D i (by have:i.1≠k:=fun e=>F (fX e);omega))
    · exact ih x fun i z=>D i (by omega)
 · obtain⟨j,V⟩:=V1 G;simp[oN G,(N j x y).1 V]
private lemma cu {p} {d : Fin p → ℕ} (D : ∀ i, 1 ≤ d i)
 {B : FS (Fin p)} {b : Bool} (z : b = true → ∀ i ∈ B, d i = 2)
 {Q : MX (zB d B) (zB d B) CC}
 (C : ∀ X ∈ ax d B b, Q * X = X * Q) :∃ a:CC,Q=a•1:=by
 let l:Fin #B≃B:=(B.equivFin).symm;let m:Fin #B→ℕ:=fun r=>d (l r).1
 let c:zA m≃zB d B :=
  ⟨fun x k=>fG (by simp[m]) (x (l.symm k)),fun u r=>u (l r),fun x=>funext fun r=>fX (by
    simp only[fG2,Fin.val_cast];exact kA (fun t=>(x t).1) (sA l r)),
   fun u=>funext fun k=>fX (by
    simp only[fG2,Fin.val_cast];exact kA (fun t=>(u t).1) (aS l k))⟩
 obtain⟨a,hα⟩:=dY (m:=m) (fun r=>D _) (Q:=reindex c.symm c.symm Q) fun r A q w=>by
   have y:reindex c c (ag r A) =of fun u v:zB d B =>
     ∏ k:B,(if h:k=l r then h▸A else (1:MX _ _ CC)) (u k) (v k):=by
    ext u v;simp only[rA,bA2,ag,zD,fA]
    refine(l.symm.prod_comp _).symm.trans (pC rfl fun k _ => ?_)
    by_cases h:k=l r
    · subst h;rw[sA l,dP rfl,dP rfl];rfl
    · have E:l.symm k≠r:=fun e=>h (by simpa using kA l e)
      rw[dN E,dN h];simp only[mA2,c,Equiv.coe_fn_symm_mk,fX2,fG2];rw[aS l]
   have o:∀ X Y:MX (zB d B) (zB d B) CC,reindex c.symm c.symm (X*Y) =reindex c.symm
    c.symm X*reindex c.symm c.symm Y :=
    fun _ _=>xE fun _ _=>by simp[mP3,←c.symm.sum_comp]
   have h:=kA (reindex c.symm c.symm) (C _ (cs z (l r) q w));rw[o,o,←y] at h;simpa using h
 refine⟨a,xE fun u v => ?_⟩
 have:=cF (cF hα (c.symm u)) (c.symm v)
 simpa[mA2,c.symm.injective.eq_iff] using this
private lemma d5 {p} {d : Fin p → ℕ} (z : ∀ i, 1 ≤ d i)
 (mp : zN d) (U : MX (zA d) (zA d) CC)
 (V : U ∈ UG (zA d) CC) (B C : mp.1) :
 ∃ S:MX (zB d C.1) (zB d B.1) CC,S≠0 ∧∀{X:MX (zB d B.1) (zB d B.1) CC}
   {Y:MX (zB d C.1) (zB d C.1) CC},
   U*af B X*Uᴴ=af C Y→S*X=Y*S:=by
 have K:=mp.2;have J:Uᴴ*U=1:=J1 V;let e:=aN z K.2.1 (au z K)
 let a (D:mp.1):(∀ E : {E:mp.1 // E≠D},zB d E.1) →
  zB d D.1→zA d :=
  fun r u=>e.symm fun E=>if h:E=D then h▸u else r ⟨E,h⟩
 let c:(∀ E : {E:mp.1 // E≠C},zB d E.1) →
  (∀ E : {E:mp.1 // E≠B},zB d E.1) →
  MX (zB d C.1) (zB d B.1) CC:=fun r s u v=>U (a C r u) (a B s v)
 have G(D:mp.1) (Z:MX (zB d D.1) (zB d D.1) CC) r u s v:af D Z (a D r u) (a D s
  v)=if r=s then Z u v else 0:=by
  simp only[af,zE]
  have hr:∀(q:∀ E : {E:mp.1 // E≠D},zB d E.1) w (E:mp.1),(fun i:E.1=>a D q w i.1)=if
   h:E=D then h▸w else q ⟨E,h⟩ :=fun q w E=>cF (aS e (fun F=>if h:F=D then h▸w else q ⟨F,h⟩)) E
  simp_rw[hr];rw[←mQ _ _ (mU D),dP rfl,dP rfl,dP rfl];by_cases l:r=s
  · subst l;rw[iP rfl,pO fun E hE=>by
     simp only[dN (nM hE),oE],xO]
  · rw[iN l];obtain⟨⟨E,H⟩,hne⟩:=V1 l
    exact mP2 _ (pY (wE ⟨H,mU E⟩) (by simp only[dN H];exact oN hne))
 let o:∀ D:mp.1,
  ((E : {E:mp.1 // E≠D})→zB d E.1)×zB d D.1≃zA d :=
  fun D=>⟨fun q=>a D q.1 q.2,fun x=>(fun E=>e x E.1,e x D),fun⟨q,u⟩=>pE2 (funext fun E=>by
    have h:=cF (aS e (fun F=>if h:F=D then h▸u else q ⟨F,h⟩)) E.1
    rwa [dN E.2] at h)
    (by
     have h:=cF (aS e (fun F=>if h:F=D then h▸u else q ⟨F,h⟩)) D
     rwa [dP rfl] at h),
   fun x=>(kA e.symm (funext fun E=>by
    by_cases h:E=D;· subst h;exact dP rfl
    · exact dN h)).trans (sA e x)⟩
 obtain⟨r,s,l⟩:∃ r s,c r s≠0:=bK fun M=>by
  have P:U=0:=xE fun x y=>by
   have h:=nN3 fun hn=>M ⟨fun E=>e x E.1,fun E=>e y E.1,hn⟩
   have W:U (a C (fun E=>e x E.1) (e x C)) (a B (fun E=>e y E.1) (e y B))=0 :=cF (cF h (e x C)) (e y
    B)
   rw[zA2];exact(congrArg₂ U (show a C _ _=x from (o C).right_inv x)
    (show a B _ _=y from (o B).right_inv y)).symm.trans W
  have:=cF (cF J (fun i=>⟨0,z i⟩)) (fun i=>⟨0,z i⟩)
  simp[P] at this
 refine⟨c r s,l,fun{X Y} he=>xE fun u v => ?_⟩
 have h1:U*af B X=af C Y*U:=by
  have:=kA (· * U) he
  rwa [mA,mA,J,mO] at this
 have hL:=cF (cF h1 (a C r u)) (a B s v);have N:(U*af B X) (a C r u) (a B s v)=(c r s*X) u v:=by
  rw[mP3,←sum_equiv (o B) (fun p=>c r p.1 u p.2*(if p.1=s then X p.2 v else 0)) (fun x=>U (a C r u)
   x*af B X x (a B s v)) (fun p=>kA (c r p.1 u p.2 * ·) (G B X p.1 p.2 s v).symm),
   uT,sG s (fun q _ A=>by simp[A]) (by simp)]
  simp[mP3]
 have O:(af C Y*U) (a C r u) (a B s v)=(Y*c r s) u v:=by
  rw[mP3,←sum_equiv (o C) (fun p=>(if r=p.1 then Y u p.2 else 0)*c p.1 s p.2 v) (fun x=>af C Y (a C
   r u) x*U x (a B s v)) (fun p=>kA (· * c p.1 s p.2 v) (G C Y r u p.1 p.2).symm),
   uT,sG r (fun q _ A=>by simp[nY A]) (by simp)]
  simp[mP3]
 exact N.symm.trans (hL.trans O)
private lemma d6 {p} {d : Fin p → ℕ} (F : ∀ i, 1 ≤ d i)
 {mp : zN d} {g : MG (zA d) CC}
 (K : g.1 ∈ UG (zA d) CC)
 (bb : ∀ h ∈ qQ mp, g * h * g⁻¹ ∈ qQ mp) :
 ∃! o:eV mp.1,(∀ B:mp.1,(ah B).map ({
    toFun:=fun X=>g.1*X*g.1ᴴ
    map_add':=fun _ _=>by simp[mul_add,add_mul]
    map_smul':=fun(r:RR) _=>by simp} :
    MX (zA d) (zA d) CC →ₗ[RR] MX (zA d) (zA d) CC) =
   ah (o B))∧o∈BA mp:=by
 obtain⟨e0,b1,_⟩:=ct F mp;let E:MX (zA d) (zA d) CC →
  (MX (zA d) (zA d) CC →ₗ[RR] MX (zA d) (zA d) CC) :=
  fun U=>{
   toFun:=fun X=>U*X*Uᴴ
   map_add':=fun _ _=>by simp[mul_add,add_mul]
   map_smul':=fun r _=>by simp}
 have a2:∀{U:MX (zA d) (zA d) CC},Uᴴ*U=1 →
  ∀ X Y,E U (X*Y-Y*X)=E U X*E U Y-E U Y*E U X:=fun{U} hU X Y=>by
  simp only[E,coe_mk,aH,xB,bX,mA];rw[←mA Uᴴ U,hU,oM2,←mA Uᴴ U,hU,oM2]
 have ac:∀{k:MG (zA d) CC},k.1∈UG (zA d) CC →(∀ h∈qQ
  mp,k*h*k⁻¹∈qQ mp) →∀ X∈xP mp,E k.1 X∈xP mp
  :=
  fun{k} hku hkn X hX=>by
   have eg:k⁻¹.1=k.1ᴴ :=uI2 (J1 hku);rw[←sK2,←e0] at hX ⊢
   refine⟨by simp[E,conjTranspose_mul,hX.1,mA],fun t => ?_⟩
   obtain⟨h,hh,eb⟩:=hX.2 t;refine⟨k*h*k⁻¹,hkn h hh,?_⟩
   change(k*h*k⁻¹).1=exp ((t:CC)•(k.1*X*k.1ᴴ))
   have he:(t:CC)•(k.1*X*k.1ᴴ)=k.1*((t:CC)•X)*k⁻¹.1:=by rw[eg];simp only[sU,mS2]
   rw[he,xU2,uW,uW,←eb]
 have ab:∀(C:mp.1),∀ X∈xP mp,∀ Y∈ah C,X*Y-Y*X∈ah C:=fun C X hX Y hY=>by
  rw[←b1] at hX;refine(show span RR {I•1}⊔⨆ D,ah D ≤(ah C).comap ({
     toFun:=fun W=>W*Y-Y*W
     map_add':=fun _ _=>by simp[add_mul,mul_add];abel
     map_smul':=fun(r:RR) _=>by simp[smul_sub]} : MX _ _ CC →ₗ[RR] _) from
   sup_le ((sL2 _ _).mpr (by
    change(I•(1:MX _ _ CC))*Y-Y*(I•1)∈ah C;simp[zero_mem]))
    (iSup_le fun D W hW=>by
     by_cases h:D=C
     · subst h;exact(bp F hW hY).1 rfl
     · change W*Y-Y*W∈ah C;rw[(bp F hW hY).2 h];exact zero_mem _))
   hX
 have H:g.1ᴴ*g.1=1:=J1 K;have b0:g.1*g.1ᴴ=1:=yU K
 have P:∀{U V:MX (zA d) (zA d) CC},U*V=1→∀ Z,E U (E V Z)=Z :=fun{U V} h Z=>by
   have hc:Vᴴ*Uᴴ=1:=by simpa[←conjTranspose_mul] using kA Matrix.conjTranspose h
   simp only[E,coe_mk,aH,←mA,h,oM2];rw[mA,hc,mO]
 have aa:fJ (E g.1):=fun a b e=>by rw[←P H a,←P H b,e]
 have aB:∀ X∈xP mp,E g.1ᴴ X∈xP mp:=by
  have M:(xP mp).map (E g.1)=xP mp
   :=Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨X,hX,rfl⟩;exact ac K bb X hX)
    (eJ _ aa _).finrank_eq.symm
  intro X hX;obtain⟨Y,hY,rfl⟩:=M▸hX;rwa [P H]
 have c2(B:mp.1):∃ C,(ah B).map (E g.1)=ah (mp:=mp) C:=by
  set J:=(ah B).map (E g.1);have aA:J≤xP mp:=by
   rintro _ ⟨X,hX,rfl⟩;exact ac K bb X (b1▸uR (le_iSup (fun D:mp.1=>ah D) B hX))
  have be:∀ X∈xP mp,∀ Y∈J,X*Y-Y*X∈J:=by
   rintro X hX _ ⟨Y,hY,rfl⟩;exact⟨_,ab B _ (aB X hX) Y hY,by rw[a2 H,P b0]⟩
  obtain⟨⟨X0,e1,Y0,e2,cm⟩,_,hBsmp⟩:=bN F B
  obtain⟨C,X1,d0,Y1,d1,c3⟩ :∃ C:mp.1,∃ X∈J,∃ Y∈ah C,X*Y-Y*X≠0 :=bK fun c5=>cm (by
    have hz:E g.1 X0*E g.1 Y0-E g.1 Y0*E g.1 X0=0 :=(show span RR {I•1}⊔⨆ C,ah C ≤ ker (⟨⟨fun Z=>E
     g.1
     X0*Z-Z*E g.1 X0,
       fun _ _=>by simp[mul_add,add_mul];abel⟩,
       fun(r:RR) _=>by simp[RingHom.id_apply,smul_sub]⟩:MX _ _ CC →ₗ[RR] _) from
      sup_le ((sL2 _ _).mpr (by change E g.1 X0*(I•1)-(I•1)*E g.1 X0=0;simp))
       (iSup_le fun C Z hZ=>nN3 fun n =>
        c5 ⟨C,_,⟨X0,e1,rfl⟩,Z,hZ,n⟩)) (b1.symm▸aA ⟨Y0,e2,rfl⟩)
    rw[←a2 H] at hz;simpa[P H] using kA (E g.1ᴴ) hz)
  let I:=J⊓ah C;have b2:∀{W},W∈ah C→W∈xP mp:=fun hW =>
   b1▸uR (le_iSup (fun D:mp.1=>ah D) C hW)
  have bt:I≠⊥:=fun G=>c3 ((sB RR).mp (G ▸⟨by
   simpa[neg_sub] using J.neg_mem (be Y1 (b2 d1) X1 d0),ab C X1 (aA d0) Y1 d1⟩))
  have dw:I=ah C:=(bN F C).2.2 I inf_le_right bt
   fun X hX Y hY=>⟨be X (b2 hX) Y hY.1,(bp F hX hY.2).1 rfl⟩
  have dm:I.comap (E g.1)⊓ah B=ah B:=hBsmp _ inf_le_right
   (fun G=>bt ((Submodule.eq_bot_iff I).mpr fun Z hZ=>by
    obtain⟨W,hW,rfl⟩:=hZ.1;have O:W∈(I.comap (E g.1)⊓ah B):=⟨hZ,hW⟩;rw[G,sB] at O;simp[O]))
   fun X hX Y hY=>⟨by
    change E g.1 _∈I;rw[a2 H];exact⟨be _ (aA ⟨X,hX,rfl⟩) _ hY.1.1,ab C _ (aA ⟨X,hX,rfl⟩) _ hY.1.2⟩,
    (bp F hX hY.2).1 rfl⟩
  exact⟨C,(lT inf_le_left (by rintro _ ⟨W,hW,rfl⟩;exact(dm▸hW).1)).symm.trans dw⟩
 choose f1 c0 using c2;have an:∀{B1 B2:mp.1},ah B1=ah B2→B1=B2 :=fun{B1 B2} e=>bK fun h =>
   let⟨⟨U,hU,V,hV,n⟩,_,_⟩:=bN F B1
   n ((bp F hU (e▸hV)).2 h)
 let o:eV mp.1:=eO f1 (Finite.injective_iff_bijective.mp
  fun B1 B2 h=>an (Submodule.ext fun X=>⟨fun m=>by
   have O:E g.1 X∈(ah B2).map (E g.1):=by rw[c0 B2,←h,←c0 B1];exact⟨X,m,rfl⟩
   obtain⟨Y,hY,e⟩:=O;rwa [aa e.symm],
   fun m=>by
    have O:E g.1 X∈(ah B1).map (E g.1):=by rw[c0 B1,h,←c0 B2];exact⟨X,m,rfl⟩
    obtain⟨Y,hY,e⟩:=O;rwa [aa e.symm]⟩))
 have hσe:∀ B,(ah B).map (E g.1)=ah (o B):=c0
 have ek:∀ C:mp.1,fJ (af C):=fun C X Y h=>xE fun u v=>by
  let e:=aN F mp.2.2.1 (au F mp.2)
  let N:(D:mp.1)→zB d D.1:=fun D i=>⟨0,F i.1⟩
  have ev(Z:MX (zB d C.1) (zB d C.1) CC):af C Z (e.symm (update N C u)) (e.symm (update
   N C v))=Z u v:=by
   simp only[af,zE,fun w D =>
    show (fun i:D.1=>e.symm (update N C w) i.1)=update N C w D from cF (aS e _) D]
   rw[←mQ _ _ (mU C),dP rfl,pO fun D hD=>by
     have q:=nM hD;rw[dN q,uN q,uN q,oE]];simp
  simpa only[ev] using cF (cF h (e.symm (update N C u))) (e.symm (update N C v))
 have ba(C:mp.1):finrank RR (ah C) =zT d C.1 (decide (C.1∈mp.3)):=(((eJ _ (ek
  C) _).finrank_eq.symm)).trans (dQ F fun h=>mp.5 C.1 (dT2 h))
 have a1:∀(U:MX (zA d) (zA d) CC) (hUu:U∈UG (zA d) CC) (B C:mp.1),(ah
  B).map (E U)=ah C →
  zC d B.1≤zC d C.1:=fun U hUu B C he=>by
  obtain⟨S,c4,c1⟩:=d5 F mp U hUu B C
  obtain⟨l,hα⟩:=cu F (fun G=>(mp.5 B.1 (dT2 G)).2) (Q:=Sᴴ*S) fun X hX=>by
    obtain⟨Y,hY,ea⟩:E U (af B X)∈ah C:=he▸⟨_,⟨X,hX,rfl⟩,rfl⟩;have hi:=c1 ea.symm
    have ef:X*Sᴴ=Sᴴ*Y:=neg_inj.mp (by
     simpa only[jM,hX.1,hY.1,mN2,nM2] using kA Matrix.conjTranspose hi)
    rw[mA,hi,←mA,←ef,mA]
  obtain⟨u0,v0,cA⟩:∃ u v,S u v≠0:=bK fun h =>c4 (xE fun u v=>nN3 fun n=>h ⟨u,v,n⟩)
  have hα0:l≠0:=by
   have hv:l=((∑ w,normSq (S w v0):RR):CC):=by
    simpa[mP3,conjTranspose_apply,RCLike.star_def,jK,nS,rU] using (cF (cF hα v0) v0).symm
   rw[hv];exact ofReal_ne_zero.mpr (lL (qP.mpr cA) (sL3 (f:=fun w=>normSq (S w v0)) (fun _ _=>qN _)
    (mU u0))).ne'
  have cj:fJ (toLin' S):=fun x y ep=>by
   have h:=kA (fun z=>l⁻¹•(Sᴴ*ᵥz)) ep
   change l⁻¹•(Sᴴ.mulVec (S*ᵥx)) =l⁻¹•(Sᴴ.mulVec (S*ᵥy)) at h
   simpa only[vV,hα,sV2,oV,sS2,iV hα0,oS] using h
  have d3:=LinearMap.finrank_le_finrank_of_injective cj
  simp only[Module.finrank_pi,zB,card_pi,kF,pK2] at d3;simpa only[zC] using d3
 have cf:g.1ᴴ∈UG (zA d) CC :=J2 (by
   change g.1ᴴᴴ*g.1ᴴ=1;rw[jJ];exact yU K)
 refine⟨o,⟨hσe,fun B => ?_⟩,fun A ⟨hτ,_⟩=>eX fun B =>
  an ((hτ B).symm.trans (hσe B))⟩
 have c6:zC d (o B).1=zC d B.1:=lT (a1 g.1ᴴ cf (o B) B (by
   rw[←hσe B,←Submodule.map_comp];have b0:g.1ᴴ*g.1=1:=J1 K
   rw[show E g.1ᴴ ∘ₗ E g.1=LinearMap.id from LinearMap.ext fun Z=>by
    simp only[LinearMap.comp_apply,LinearMap.id_apply,E,coe_mk,aH,jJ,mA]
    rw[b0,mO,←mA,b0,oM2],Submodule.map_id]))
  (a1 g.1 K B (o B) (hσe B))
 have d2:zT d B.1 (decide (B.1∈mp.3)) =
  zT d (o B).1 (decide ((o B).1∈mp.3)):=by
  rw[←ba,←ba,←hσe B];exact(eJ _ aa _).finrank_eq
 have d4:∀{E1 E2:mp.1},E1.1∉mp.3→E2.1∈mp.3 → zC d E1.1=zC d E2.1 →
  zT d E1.1 (decide (E1.1∈mp.3)) ≠
   zT d E2.1 (decide (E2.1∈mp.3)):=fun{E1 E2} h1 h2 hdm M=>by
  obtain⟨h3,hq⟩:=mp.5 E2.1 h2;set k:=2^(#E2.1-1)
  have er:4≤k:=le_trans (by norm_num:4≤2^2) (Nat.pow_le_pow_right (by omega) (by omega:2≤#E2.1-1))
  have cB:2 ^ #E2.1=2*k:=by
   dsimp only[k];cases c : #E2.1;· omega
   · simp[pow_succ']
  have c7:zC d E1.1=2*k:=hdm.trans (by
   rw[zC,pC rfl fun i hi=>hq i hi,pR,cB])
  simp only[zT,dF2 h1,dT3 h2,bF2,↓reduceIte,c7,cB] at M;have eB:(2*k)^2-1≤k*(2*k+1):=by
   split_ifs at M;· exact M.le
   · exact M.le.trans (Nat.mul_le_mul_left k (by omega))
  have h4:4*(k*k)=(2*k)^2:=(by ring);have h2:k*(2*k+1)=2*(k*k)+k:=by ring
  have eA:4*k≤k*k:=(by nlinarith);omega
 exact⟨c6,⟨fun hs=>bK fun G=>d4 G hs c6.symm d2,fun G=>bK fun hs=>d4 hs G c6 d2.symm⟩⟩
private lemma d7 {p} {d : Fin p → ℕ} (Y : ∀ i, 1 ≤ d i)
 {B1 B2 : FS (Fin p)} (h : zC d B1 = zC d B2)
 (q : ∀ i ∈ B1, d i = 2) (r : ∀ i ∈ B2, d i = 2) :
 ∃ c:B1≃B2,(∀(u:zB d B1) (j:B2),(zZ d B1 B2 h u j).1=(u (c.symm j)).1)
  ∧(zZ d B1 B2 h∘zU d B1 =zU d B2∘zZ d B1 B2 h):=by
 have aa:zC d B1=2 ^ #B1 :=(pC rfl fun i e=>q i e).trans (by simp)
 have ab:zC d B2=2 ^ #B2 :=(pC rfl fun i e=>r i e).trans (by simp)
 have a1 : #B1=#B2 :=pJ (le_refl 2) (aa.symm.trans (h.trans ab))
 let F:∀ m:ℕ,(Fin m→ℕ)→ℕ:=fun m =>Nat.rec (fun _=>0) (fun k rec g=>rec (fun j=>g j.succ)+2^k*g 0) m
 have P(l:List (Fin p)):(∀ i∈l,d i=2) → zV d l=2^l.length ∧∀ f:(k:Fin l.length)→Fin (d (l.get
  k)),(lE d l f).1=F l.length (fun k=>(f k).1):=by
  induction l with
  | nil=>exact fun _=>⟨rfl,fun _=>rfl⟩
  | cons a l ih =>
   intro Z;obtain⟨V,ac⟩:=ih (fun i e=>Z i (List.mem_cons_of_mem a e))
   have ha:d a=2:=Z a List.mem_cons_self;refine⟨by simp[zV,ha,V,pow_succ'],fun f => ?_⟩
   change(lE d l (fun k=>f k.succ)).1+zV d l*(f 0).1=_
   exact congrArg₂ (· + ·) (ac fun k=>f k.succ) (kA (· * (f 0).1) V)
 let w:=B1.sort (· ≤ ·);let y:=B2.sort (· ≤ ·)
 have U:w.length=y.length:=by rw[length_sort,length_sort,a1]
 let W:Fin w.length≃B1 :=
  (fG (length_sort (· ≤ ·))).trans (B1.orderIsoOfFin rfl).toEquiv
 let X:Fin y.length≃B2 :=
  (fG (length_sort (· ≤ ·))).trans (B2.orderIsoOfFin rfl).toEquiv
 let c:B1≃B2:=W.symm.trans ((fG U).trans X)
 have G(u:zB d B1):zZ d B1 B2 h u =fun j:B2=>⟨(u (c.symm j)).1,by
  rw[r j.1 j.2,←q _ (c.symm j).2];exact(u _).2⟩:=by
   let v:zB d B2:=fun j =>⟨(u (c.symm j)).1,by rw[r j.1 j.2,←q _ (c.symm j).2];exact(u _).2⟩
   suffices (zY d B2 v).1=(zY d B1 u).1 by
    apply(zY d B2).injective
    simp only[zZ,trans_apply,aS];exact fX this.symm
   have ad:=(P w fun i e=>q i ((mem_sort (· ≤ ·)).mp e)).2
   have an:=(P y fun i e=>r i ((mem_sort (· ≤ ·)).mp e)).2
   change(lE d y _).1=(lE d w _).1;rw[an,ad];have a2:∀(M C:ℕ) (hm:M=C) (g1:Fin M→ℕ) (g2:Fin C→ℕ),
    (∀ k:Fin C,g2 k=g1 (fG hm.symm k))→F C g2=F M g1:=by
    rintro m _ rfl g1 g2 hg;congr 1;funext k;exact hg k
   refine a2 w.length y.length U _ _ fun k => ?_
   dsimp only[v,c,W,X,trans_apply,symm_trans_apply,Equiv.piCongrRight_apply,Pi.map_apply,
    Equiv.piCongrLeft'_apply,fG2]
   simp only[Equiv.symm_symm];exact kA (fun j:B1=>(u j).1) (by simp)
 refine⟨c,fun u j=>by rw[G],funext fun u => ?_⟩
 have H(i:B1):1≤d i.1:=Y i.1;have J(i:B2):1≤d i.1:=Y i.1;let O:zB d B1:=fun i=>⟨0,H i⟩
 let N:zB d B1:=fun i=>⟨d i.1-1,Nat.sub_lt (H i) Nat.one_pos⟩
 let E:zB d B2:=fun i=>⟨0,J i⟩
 let D:zB d B2:=fun i=>⟨d i.1-1,Nat.sub_lt (J i) Nat.one_pos⟩
 have A:zZ d B1 B2 h O=E:=by ext j;simp[G,O,E]
 have z:zZ d B1 B2 h N=D:=by ext j;simp[G,N,D,q _ (c.symm j).2,r j.1 j.2]
 simp only[comp_apply,zU,dP H,dP J,swap_apply_def];by_cases o:u=O
 · subst o;rw[iP rfl,A,iP rfl,z]
 · by_cases K:u=N
   · subst K;rw[iN o,iP rfl,A,z,iN (fun he:D=E=>o ((zZ d B1 B2 h).injective (z.trans
      (he.trans A.symm)))),iP rfl]
   · rw[iN o,iN K,iN (fun he:zZ d B1 B2 h u=E =>
       o ((zZ d B1 B2 h).injective (he.trans A.symm))),
      iN (fun he:zZ d B1 B2 h u=D =>
       K ((zZ d B1 B2 h).injective (he.trans z.symm)))]
private lemma bq {p} {d : Fin p → ℕ} (hd : ∀ i, 1 ≤ d i)
 {mp : zN d} (B : mp.evenBilBlocks) :
 ao d B.1∈zQ d B.1 ∧ao d B.1*ao d B.1=1 ∧(ao d B.1)ᴴ=ao d B.1 ∧
  (ao d B.1).det = -1:=by
 obtain⟨a2,Z⟩:=F1 B.2;obtain⟨aA,D⟩:=mp.5 B.1 a2;have O:∀ i:B.1,1≤d i.1:=fun i=>hd i.1
 let c:=zU d B.1;let l:zB d B.1:=fun i=>⟨0,O i⟩
 let o:zB d B.1:=fun i=>⟨d i.1-1,Nat.sub_lt (O i) Nat.one_pos⟩
 have hπ:c=swap l o:=dP O;have r:l≠o:=by
  obtain⟨Y,W⟩:=yC2 (by omega:0<#B.1);intro h;have:=kA Fin.val (cF h ⟨Y,W⟩)
  simp[l,o,D Y W] at this
 have N u:c (c u)=u:=by simp[hπ]
 have X:ao d B.1*ao d B.1=1:=by
  ext u v;simp only[mP3,ao,mul_ite,xO,xZ2,mA2];rw[sG (c v)]
  · rw[iP rfl];congr 1;exact propext ⟨fun J=>by rw[J,N],fun J=>by rw[J,N]⟩
  · intro k _ K;exact iN K
  · intro E;exact fE (E (mU _))
 have V:(ao d B.1)ᴴ=ao d B.1:=by
  ext u v;simp only[cT,ao,apply_ite star,star_one,sZ2]
  congr 1;exact propext ⟨fun h=>by rw[h,N],fun h=>by rw[h,N]⟩
 have hu:ao d B.1∈UG (zB d B.1) CC :=J2 (by rw[sT,V,X])
 have hJ:(ao d B.1)ᵀ*zP d B.1*ao d B.1 =zP d B.1:=by
  ext u v;have ab:((ao d B.1)ᵀ*zP d B.1*ao d B.1) u v =zP d B.1 (c u) (c v):=by
   simp only[mP3,tA,ao];rw[sG (c v)]
   · rw[iP rfl,xO,sG (c u)]
     · rw[iP rfl,oX]
     · intro k _ K;rw[iN K,zX]
     · intro E;exact fE (E (mU _))
   · intro k _ K;rw[iN K,xZ2]
   · intro E;exact fE (E (mU _))
  rw[ab];let F:zB d B.1→zB d B.1:=fun w i =>⟨1-(w i).1,by have:=D i.1 i.2;omega⟩
  have G:F l=o:=funext fun i=>fX (by simp[F,l,o,D i.1 i.2])
  have H:F o=l:=funext fun i=>fX (by simp[F,l,o,D i.1 i.2])
  have U:zP d B.1 o l=zP d B.1 l o:=by
   change(∏ i:B.1,if (o i).1=0∧(l i).1=1 then (1:CC) else if (o i).1=1∧(l i).1=0 then -1 else 0) =∏
    i:B.1,if (l i).1=0∧(o i).1=1 then 1 else if (l i).1=1∧(o i).1=0 then -1 else 0
   dsimp only[l,o]
   have hL:(∏ i:B.1,(if d i.1-1=0∧0=1 then (1:CC) else if d i.1-1=1∧0=0 then -1 else 0))=(-1:CC)
    ^#B.1 :=(pC rfl fun i _ =>
     show _=(-1:CC) by simp[D i.1 i.2]).trans (by simp)
   have hR:∏ i:B.1,(if 0=0∧d i.1-1=1 then (1:CC) else if 0=1∧d i.1-1=0 then -1 else 0)=1 :=
    pO fun i _=>by simp[D i.1 i.2]
   rw[hL,hR,Even.neg_one_pow Z]
  have q:∀ a b,b≠F a→zP d B.1 a b=0:=fun a b ac=>by
   obtain⟨i,hi⟩:=V1 ac;refine pY (mU i) ?_
   have:=D i.1 i.2;have:=(a i).2;have:=(b i).2
   have P:(b i).1≠1-(a i).1:=(fun J=>hi (fX J));rw[iN (by omega),iN (by omega)]
  have M:fJ F:=fun a b h=>funext fun i=>fX (by
   have P:1-(a i).1=1-(b i).1:=kA Fin.val (cF h i)
   have:=D i.1 i.2;have:=(a i).2;have:=(b i).2;omega)
  simp only[hπ,swap_apply_def]
  by_cases y:u=l<;>by_cases z:u=o <;> by_cases A:v=l<;>by_cases C:v=o
  all_goals first | exact fE (r (y.symm.trans z)) |
   exact fE (r (A.symm.trans C)) | skip
  · subst y A;simp[q o o (by rw[H];exact r.symm),q l l (by rw[G];exact r)]
  · subst y C;simp[r.symm,U]
  · subst y;simp[l,o,A,C,q o v (by rw[H];exact A),q l v (by rw[G];exact C)]
  · subst z A;simp[r.symm,U]
  · subst z C;simp[l,o,r.symm,q l l (by rw[G];exact r),q o o (by rw[H];exact r.symm)]
  · subst z;simp[l,o,r.symm,A,C,q l v (by rw[G];exact C),q o v (by rw[H];exact A)]
  · subst A;rw[iN y,iN z,iP rfl,q u o (fun h=>y (M (h.symm.trans G.symm))),q u l (fun h=>z (M
     (h.symm.trans H.symm)))]
  · subst C;rw[iN y,iN z,iN r.symm,iP rfl,q u l (fun h=>z (M (h.symm.trans H.symm))),q u o (fun h=>y
     (M (h.symm.trans G.symm)))]
  · simp[l,o,y,z,A,C]
 have aa:(ao d B.1).det = -1:=by
  rw[Matrix.det_apply,sG (swap l o)]
  · have an:(∏ x,ao d B.1 (swap l o x) x)=1 :=pO fun x _=>by dsimp only[ao];rw[←hπ,iP rfl]
    rw[an,sign_swap r];simp
  · intro e _ hσ
    have⟨v,P⟩:∃ v,e v≠c v:=by
     by_contra a1;exact hσ (eX fun v =>
      (nN3 fun h=>a1 ⟨v,h⟩).trans (cF (kA (⇑) hπ) v))
    have ad:∏ i,ao d B.1 (e i) i=0 :=pY (mU v) (iN P);rw[ad,sZ4]
  · intro E;exact fE (E (mU _))
 exact⟨⟨hu,hJ⟩,X,V,aa⟩
private lemma b6 {p} {d : Fin p → ℕ} (D : ∀ i, 1 ≤ d i)
 (mp : zN d) (a : mp.evenBilBlocks → ZMod 2) :
 (qH (qK mp a)).1=yP mp.1 (fun B =>
  if h:B.1∈mp.evenBilBlocks then (if a ⟨B.1,h⟩=0 then 1 else ao d B.1) else 1):=by
 ext x y;change(if x=qK mp a y then (1:CC) else 0)=∏ B:mp.1,_
 by_cases o:x=qK mp a y
 · rw[iP o];symm;refine pO fun B _ => ?_
   by_cases h:B.1∈mp.evenBilBlocks
   · have c:=bT mp a y ⟨B.1,h⟩;rw[show qJ mp a y=x from o.symm] at c
     simp only[dP h];by_cases q:a ⟨B.1,h⟩=0
     · simp only[iP q] at c ⊢;rw[c];exact oE _
     · simp only[iN q,ao] at c ⊢;exact iP c
   · have c:(fun i:B.1=>x i.1)=fun i:B.1=>y i.1:=funext fun i=>by
      rw[o];exact dN fun⟨C,r⟩=>h (by
       have:C.1=B.1:=bK fun u =>D1 (mp.2.2.1 (mp.4 (F1 C.2).1) B.2 u) r i.2
       exact this▸C.2)
     dsimp only;rw[dN h,show (1:MX (zB d B.1) (zB d B.1) CC) (fun i=>x i.1) (fun i=>y
      i.1)=1 by rw[c];exact oE _]
 · rw[iN o];symm;by_contra z;have A:=pN2 z;refine o (funext fun i => ?_)
   by_cases w:i∈zH d
   · obtain⟨B,v,l⟩:=yB (mp.2.2.2▸w);have e:=A ⟨B,v⟩ (mU _);by_cases h:B∈mp.evenBilBlocks
     · have c:=cF (bT mp a y ⟨B,h⟩) ⟨i,l⟩;simp only[dP h] at e
       by_cases q:a ⟨B,h⟩=0<;>simp only[q,↓reduceIte,mA2,
        ao,ne_eq,ite_eq_right_iff,nO,imp_false,Classical.not_not] at e c
       · exact(cF e ⟨i,l⟩).trans c.symm
       · exact(cF e ⟨i,l⟩).trans c.symm
     · simp only[dN h,mA2,ne_eq,ite_eq_right_iff,nO,imp_false,Classical.not_not] at e
       have c:qJ mp a y i=y i:=dN fun⟨C,r⟩=>h (by
        have:C.1=B:=bK fun u =>D1 (mp.2.2.1 (mp.4 (F1 C.2).1) v u) r l
        exact this▸C.2)
       exact(cF e ⟨i,l⟩).trans c.symm
   · have:d i=1:=by
      simp only[zH,mF,mU,tA2] at w
      have:=D i;omega
     exact fX (by have:=(x i).2;have:=(y i).2;omega)
private lemma fn {p} {d : Fin p → ℕ} (l : ∀ i, 1 ≤ d i)
 (mp : zN d) (c : qC mp)
 (o : (qL mp c).1 ∈ UG (zA d) CC)
 (v : ∀ h ∈ qQ mp, qL mp c * h * (qL mp c)⁻¹ ∈
  qQ mp)
 (u : ∀ (B : mp.1) (U : MX (zB d B.1) (zB d B.1) CC), ∃ U' : MX (zB d
  (c.perm.1 B).1) (zB d (c.perm.1 B).1) CC, (qL mp c).1 * af B U * (qL
  mp c).1ᴴ = af (c.perm.1 B) U') (B : mp.1) :
 (ah B).map ({
   toFun:=fun X=>(qL mp c).1*X*(qL mp c).1ᴴ
   map_add':=fun _ _=>by simp[Matrix.mul_add,Matrix.add_mul]
   map_smul':=fun(_:RR) _=>by simp} :
   MX (zA d) (zA d) CC →ₗ[RR] MX (zA d) (zA d) CC) =
 ah (c.perm.1 B):=by
 obtain⟨a,⟨hσ,_⟩,_⟩:=d6 l o v;suffices a B=c.perm.1 B by rw[←this,hσ B]
 obtain⟨_,⟨U,_,rfl⟩,Y,hY,hne⟩:=(bN l B).1;obtain⟨U',z⟩:=u B U
 obtain⟨V,_,A⟩:(qL mp c).1*Y*(qL mp c).1ᴴ ∈
  ah (a B):=hσ B▸⟨Y,hY,rfl⟩
 by_contra w;have C:((qL mp c).1*af B U*(qL mp c).1ᴴ) *((qL mp
  c).1*Y*(qL mp c).1ᴴ) =((qL mp c).1*Y*(qL mp c).1ᴴ) *
  ((qL mp c).1*af B U*(qL mp c).1ᴴ):=by
  rw[z,←A];exact b4 l mp.2 (nY w) U' V
 have q:=J1 o;set W:=(qL mp c).1;set Z:=af B U*Y-Y*af B U;have y:W*Z*Wᴴ=0:=by
  have E:W*Z*Wᴴ=(W*af B U*Wᴴ) *(W*Y*Wᴴ)-(W*Y*Wᴴ) *(W*af B U*Wᴴ):=by
   simp only[Z,Matrix.mul_sub,Matrix.sub_mul,mA];have e:Wᴴ*W=1:=q;rw[←mA Wᴴ W,e,oM2, ←mA Wᴴ W,e,oM2]
  rw[E,C,bS2]
 have e:Wᴴ*W=1:=q;have r:Z=Wᴴ*(W*Z*Wᴴ)*W:=by
  have D:Z=(Wᴴ*W)*Z*(Wᴴ*W):=(by rw[e,oM2,mO]);exact D.trans (by simp only[mA])
 rw[y,mZ,zM] at r;exact hne r
private lemma cv {p} {d : Fin p → ℕ} : (∀ a c:eV (zA d),qH (a*c)=qH a*qH c)
 ∧ qH (1:eV (zA d))=1 ∧ (∀ a:eV (zA d),(qH a).1∈UG (zA d) CC) ∧
 (∀(a:eV (zA d)) (A:MX (zA d) (zA d) CC), (qH a).1*A*(qH a).1ᴴ = of
 fun x y=>A (a⁻¹ x) (a⁻¹ y)) ∧
 (∀{a c:eV (zA d)},(qH a).1=(qH c).1 → a=c):=by
 have i(a c:eV (zA d)):qH (a*c)=qH a*qH c:=uX (permMat_mul a c).symm
 have l:qH (1:eV (zA d))=1:=uX (xE fun x y=>by simp[qH,mA2];rfl)
 have q(a:eV (zA d)):(qH a).1∈UG (zA d) CC:=J2 (by
   have v:(qH a).1ᴴ=(qH a⁻¹).1:=by
    ext x y;simp only[qH,fA,cT,Perm.inv_def,apply_ite star,star_one,sZ2]
    exact if_congr ⟨fun h=>by rw[h,a.symm_apply_apply],fun h=>by rw[h,a.apply_symm_apply]⟩ rfl rfl
   rw[sT,v,←uW,←i,vC,l];rfl)
 have o (a:eV (zA d)) (A:MX (zA d) (zA d) CC) :
  (qH a).1*A*(qH a).1ᴴ=of fun x y=>A (a⁻¹ x) (a⁻¹ y):=by
  have e (u k:zA d):(u=a k)↔k=a⁻¹ u:=⟨fun h=>by simp[h],fun h=>by simp[h]⟩
  ext x y;simp[mP3,qH,e]
 have r:∀{a c:eV (zA d)},(qH a).1=(qH c).1 → a=c :=fun{a c} hm=>eX fun x=>bK fun
  h=>(@nO CC _ _) (by simpa[qH,h] using cF (cF hm (a x)) x)
 exact⟨i,l,q,o,r⟩
private lemma d8 {p} {d : Fin p → ℕ} (h : ∀ i, 1 ≤ d i) (mp : zN d) (a c : BA mp) :
 qF mp.2 (a*c).1 (fun B=>((a*c).2 B).1) = qF mp.2 a.1 (fun
 B=>(a.2 B).1) *
   qF mp.2 c.1 (fun B=>(c.2 B).1):=by
 have e:=mp.2;refine eX fun x=>(aN h e.2.1 (au h e)).injective (funext fun B =>
  (pR2 e (a*c).1 (fun D=>((a*c).2 D).1) x B).trans (((cZ d _ _ _ (((c.2 _).1).symm.trans (kA (fun
   D:mp.1=>zC d D.1) (c.1.apply_symm_apply _))) (((a.2 _).1).symm.trans (kA (fun
   D:mp.1=>zC d D.1) (a.1.apply_symm_apply B))) (fun j=>x j.1)).symm.trans (kA _ (pR2 e
   c.1 (fun D=>(c.2 D).1) x (a.1⁻¹ B)).symm)).trans (pR2 e a.1 (fun D=>(a.2 D).1) (qE e c.1
   (fun D=>(c.2 D).1) x) B).symm))
private lemma fo {p} {d : Fin p → ℕ} (h : ∀ i, 1 ≤ d i) (mp : zN d)
 (a : BA mp) (M : (B : mp.1) → MX (zB d B.1) (zB d B.1) CC) :
 (qH (qF mp.2 a.1 fun B=>(a.2 B).1)).1*yP mp.1 M * (qH
  (qF mp.2 a.1 fun B=>(a.2 B).1)).1ᴴ =
 yP mp.1 fun B =>
  let l:=zZ d (a.1⁻¹ B).1 B.1 ((a.2 (a.1⁻¹ B)).1.symm.trans
   (kA (fun D:mp.1=>zC d D.1) (a.1.apply_symm_apply B)))
  reindex l l (M (a.1⁻¹ B)):=by
 have c:=mp.2
 have q:(qF c a.1 fun B=>(a.2 B).1)⁻¹ =qF c a⁻¹.1 fun B=>(a⁻¹.2 B).1 :=
  iR2 ((d8 h mp a a⁻¹).symm.trans (by
   rw[mul_inv_cancel];exact eX fun x=>(aN h c.2.1 (au h c)).injective
    (funext fun B=>(pR2 c (1:eV mp.1) (fun _=>rfl) x B).trans ((zY d
     B.1).symm_apply_apply _))))
 have u {B1 B2:FS (Fin p)} (e:B1=B2) (z:zA d) :
  (zY d B1 fun i=>z i.1).1=(zY d B2 fun i=>z i.1).1:=by
  subst e;rfl
 have r {A B1 B2:FS (Fin p)} (e:B1=B2) (e1:zC d B1=zC d A)
  (e2:zC d A=zC d B2) (z:zA d) :
  zZ d B1 A e1 (fun i=>z i.1) =(zZ d A B2 e2).symm (fun i=>z i.1) :=
  (zY d A).injective (fX (by
   dsimp only[zZ,trans_apply,symm_trans_apply,Equiv.symm_symm];rw[aS,aS];exact u e z))
 have o (z:zA d) (B:mp.1) :(fun i:(a.1.symm B).1=>qE c a⁻¹.1 (fun D=>(a⁻¹.2
  D).1) z i.1) =(zZ d (a.1⁻¹ B).1 B.1 ((a.2 (a.1⁻¹ B)).1.symm.trans (kA (fun
  D:mp.1=>zC d D.1) (a.1.apply_symm_apply B)))).symm
    (fun i=>z i.1) :=
  (pR2 c a⁻¹.1 (fun D=>(a⁻¹.2 D).1) z (a.1.symm B)).trans
   (r (kA Subtype.val (show (a⁻¹.1)⁻¹ (a.1.symm B)=B from a.1.apply_symm_apply B)) _ _ z)
 rw[(@cv p d).2.2.2.1,q];ext x y;simp only[fA,zE,rA,bA2];rw[←a.1.symm.prod_comp]
 exact pC rfl fun B _=>congrArg₂ (M (a.1.symm B)) (o x B) (o y B)
private lemma fp {p} {d : Fin p → ℕ} (w : ∀ i, 1 ≤ d i) (mp : zN d) : qL mp
 1=1 ∧ (∀ a b:qC mp, qL mp (a*b)=qL mp a*qL mp b) ∧ (∀
 c:qC mp, (qL mp c).1∈UG (zA d) CC) ∧ (∀(o:BA mp) (M:(B:mp.1)→MX
 (zB d B.1) (zB d B.1) CC), (qH (qF mp.2 o.1 fun B=>(o.2
 B).1)).1 * yP mp.1 M * (qH (qF mp.2 o.1 fun B=>(o.2 B).1)).1ᴴ = yP
 mp.1 fun B =>
   let r:=zZ d (o.1⁻¹ B).1 B.1 ((o.2 (o.1⁻¹ B)).1.symm.trans (by simp))
   reindex r r (M (o.1⁻¹ B))):=by
 have q:=mp.2;have ac:=aZ w q.2.1 (au w q);obtain⟨C,J,F,a1,H⟩ := @cv p d
 let z:(mp.evenBilBlocks→ZMod 2)→(B:mp.1) →
  MX (zB d B.1) (zB d B.1) CC:=fun l B =>
  if h:B.1∈mp.evenBilBlocks then if l ⟨B.1,h⟩=0 then 1 else ao d B.1 else 1
 have A:∀ l,(qH (qK mp l)).1=yP mp.1 (z l) :=b6 w mp
 have V:∀ η₁ η₂,qK mp (η₁+η₂) =qK mp η₁*qK mp η₂:=fun η₁ η₂=>H (by
  rw[C,uW,A,A,A,ac];refine kA (yP mp.1) (funext fun B => ?_)
  by_cases h:B.1∈mp.evenBilBlocks
  · simp only[z,dP h,Pi.add_apply];have U:∀ x:ZMod 2,x=0∨x=1:=fun x=>by
     fin_cases x;exacts[oL rfl,oR rfl]
    rcases U (η₁ ⟨B.1,h⟩) with O|O<;>rcases U (η₂ ⟨B.1,h⟩) with P|P <;>
     simp[O,P,(bq w ⟨B.1,h⟩).2.1,show (1:ZMod 2)+1=0 from rfl]
  · simp[z,h])
 have ab:qF (d:=d) q (1:eV mp.1) (fun _=>rfl)=1 :=eX fun x=>(aN w q.2.1 (au w
  q)).injective (funext fun B =>
   (pR2 q (1:eV mp.1) (fun _=>rfl) x B).trans ((zY d B.1).symm_apply_apply _))
 have W:=d8 w mp;have G:=fo w mp
 have X(o:BA mp) (l:mp.evenBilBlocks→ZMod 2):let pσ:=qF q o.1 fun B=>(o.2 B).1
  pσ*qK mp l*pσ⁻¹=qK mp (qD o l):=H (by
   let pσ:=qF q o.1 fun B=>(o.2 B).1
   have a2:(qH pσ⁻¹).1=(qH pσ).1ᴴ:=by
    rw[show qH pσ⁻¹=(qH pσ)⁻¹ from iR2 (by rw[←C,mul_inv_cancel pσ,J])]
    exact uI2 (J1 (F pσ))
   rw[C,C,uW,uW,a2,A l,G,A];refine kA (yP mp.1) (funext fun B => ?_)
   by_cases h:B.1∈mp.evenBilBlocks
   · have y:=evenBil_of_blockAut_inv o ⟨B.1,h⟩;simp only[z,dP h,dP y]
     change _=if l ⟨(o.1⁻¹ B).1,y⟩=0 then _ else _;by_cases E:l ⟨(o.1⁻¹ B).1,y⟩=0
     · rw[iP E,iP E];ext;simp[mA2]
     · rw[iN E,iN E]
       have N:zC d (o.1⁻¹ B).1=zC d B.1 :=(o.2 (o.1⁻¹ B)).1.symm.trans (kA (fun
        D:mp.1=>zC d D.1) (o.1.apply_symm_apply B))
       obtain⟨_,_,K⟩:=d7 w N (mp.5 _ (F1 y).1).2 (mp.5 _ (F1 h).1).2
       let r:=zZ d (o.1⁻¹ B).1 B.1 N
       ext u v;dsimp only[reindex_apply,submatrix_apply,ao,of_apply]
       exact if_congr ⟨fun e=>(aS r u).symm.trans ((kA r e).trans ((cF K (r.symm v)).trans (kA
        (zU d B.1) (aS r v)))),fun e=>r.injective ((aS r u).trans (e.trans ((kA
        (zU d B.1) (aS r v).symm).trans (cF K (r.symm v)).symm)))⟩ rfl rfl
   · have y:(o.1⁻¹ B).1∉mp.evenBilBlocks:=fun y=>h (by
      simpa using evenBil_of_blockAut_inv o⁻¹ ⟨(o.1⁻¹ B).1,y⟩)
     simp only[z,dN h,dN y];ext;simp[mA2])
 have Z:qL mp 1=1:=uX (by
  change(qH (qK mp 0)).1*(qH (qF q 1 _)).1=1
  rw[A,show z 0=fun _=>1 from funext fun _=>by simp[z],bm w q.2.1 (au w q),ab,J,oX];rfl)
 have Y(a b:qC mp):qL mp (a*b)=qL mp a*qL mp b:=by
  dsimp only[qL]
  change qH (qK mp (a.refl+qD a.perm b.refl)) *qH (qF
   q (a.perm*b.perm).1 _)=_
  rw[V,←X a.perm b.refl,W a.perm b.perm]
  simp only[←C];exact kA qH (by simp only[aX,inv_mul_cancel_left])
 have aa c:(qL mp c).1∈UG (zA d) CC:=mM _ (F _) (F _);exact⟨Z,Y,aa,G⟩
private lemma bC {p} {d : Fin p → ℕ} (q : ∀ i, 1 ≤ d i) (mp : zN d) : qL mp
 1=1 ∧ (∀ a b:qC mp, qL mp (a*b)=qL mp a*qL mp b) ∧ (∀
 c:qC mp, (qL mp c).1∈UG (zA d) CC) ∧ (∀ c:qC mp,∀
 h∈qQ mp, qL mp c*h*(qL mp c)⁻¹∈qQ mp) ∧ (∀
 c:qC mp,∀ B:mp.1, (ah B).map ({
    toFun:=fun X=>(qL mp
 c).1*X*(qL mp c).1ᴴ
    map_add':=fun _ _=>by simp[Matrix.mul_add,Matrix.add_mul]
    map_smul':=fun(_:RR) _=>by simp} :
    MX (zA d) (zA d) CC →ₗ[RR] MX (zA d) (zA d) CC) =
  ah (c.perm.1 B)):=by
 have O:=mp.2;have N:=aZ q O.2.1 (au q O);obtain⟨c3,c2,V,a1⟩:=fp q mp
 let r:(mp.evenBilBlocks→ZMod 2)→(B:mp.1) →
  MX (zB d B.1) (zB d B.1) CC:=fun l B =>
  if h:B.1∈mp.evenBilBlocks then if l ⟨B.1,h⟩=0 then 1 else ao d B.1 else 1
 have aa:∀ l,(qH (qK mp l)).1=yP mp.1 (r l) :=b6 q mp
 have b2:∀{B1 B2:FS (Fin p)} (h:zC d B1=zC d B2),(∀ i∈B1,d i=2)→(∀ i∈B2,d i=2) → reindex
  (zZ d B1 B2 h) (zZ d B1 B2 h) (zP d B1) =
   zP d B2:=fun{B1 B2} h h1 h2=>by
  obtain⟨W,c0,_⟩:=d7 q h h1 h2;set o:=zZ d B1 B2 h
  have c4(w:zB d B2) (i:B1):(o.symm w i).1=(w (W i)).1:=by
   have h1:=c0 (o.symm w) (W i);rw[aS,sA] at h1;exact h1.symm
  ext u v;simp only[rA,bA2,zP,c4];exact W.prod_comp fun j =>
   if (u j).1=0∧(v j).1=1 then (1:CC) else if (u j).1=1∧(v j).1=0 then -1 else 0
 have c5 (A B C D E:MX (zA d) (zA d) CC):A*B*C*(D*E)=A*(B*C*D)*E:=by simp only[mA]
 have aA:∀ c:qC mp,∀ h∈qQ mp,
  qL mp c*h*(qL mp c)⁻¹∈qQ mp:=fun c h hh=>by
  rw[←sK2,aW q mp] at hh ⊢;obtain⟨z,M,hz,hM,c7⟩:=hh
  have c6:(qL mp c)⁻¹.1=(qL mp c).1ᴴ :=uI2 (J1 (V c))
  let M1:(B:mp.1)→MX (zB d B.1) (zB d B.1) CC:=fun B =>
   let o:=zZ d (c.perm.1⁻¹ B).1 B.1
    ((c.perm.2 (c.perm.1⁻¹ B)).1.symm.trans (by simp))
   reindex o o (M (c.perm.1⁻¹ B))
  let M2:(B:mp.1)→MX (zB d B.1) (zB d B.1) CC:=fun B =>
   r c.refl B*M1 B*(r c.refl B)ᴴ
  refine⟨z,M2,hz,fun B => ?_,?_⟩
  · set C:=c.perm.1⁻¹ B
    have P:zC d C.1=zC d B.1 :=(c.perm.2 C).1.symm.trans (by simp[C])
    have a2:B.1∈mp.3↔C.1∈mp.3:=by simpa[C] using (c.perm.2 C).2
    set o:=zZ d C.1 B.1 P;have y:=hM C
    have G:M1 B∈zS d B.1 (decide (B.1∈mp.3)):=by
     have ab:∀{U},U∈UG (zB d C.1) CC → reindex o o U∈UG (zB d B.1) CC:=fun{U} hU =>
      J2 (by
       change reindex o o Uᴴ*reindex o o U=1
       ext u v;simpa[mP3,←o.symm.sum_comp,mA2] using cF (cF (J1 hU) (o.symm u)) (o.symm v))
     by_cases J:B.1∈mp.3
     · have K:=a2.mp J;have h1:=(mp.5 C.1 K).2;have h2:=(mp.5 B.1 J).2
       have ba : #C.1=#B.1:=pJ (le_refl 2) (by
        simpa[zC,pC rfl fun i Z=>h1 i Z,pC rfl fun i Z=>h2 i Z] using P)
       have ac:∀{U},U∈zQ d C.1 → reindex o o U∈zQ d
        B.1:=fun{U} ⟨hU,hUJ⟩ =>
        ⟨ab hU,by
         rw[←b2 P h1 h2];change reindex o o Uᵀ*reindex o o (zP d C.1)*reindex o o U=_
         ext u v;simp only[mP3,rA,bA2,tA]
         exact((sC rfl fun x _=>kA (· * _) (o.symm.sum_comp fun a=>U a (o.symm u)*zP d C.1 a
          (o.symm x))).trans (o.symm.sum_comp fun b=>(∑ a,U a (o.symm u)*zP d C.1 a b)*U b
          (o.symm v))).trans
          (by simpa only[mP3,tA] using cF (cF hUJ (o.symm u)) (o.symm v))⟩
       simp only[zS,dT3 J,dT3 K,↓reduceIte,ba] at y ⊢;split_ifs at y ⊢
       · exact ac y
       · exact⟨ac y.1,by rw[show M1 B=reindex o o (M C) from rfl,dR,y.2]⟩
     · have K:C.1∉mp.3:=mt a2.mpr J
       simp only[zS,dF2 J,dF2 K,bF2,↓reduceIte] at y ⊢
       exact⟨ab y.1,by rw[show M1 B=reindex o o (M C) from rfl,dR,y.2]⟩
    dsimp only[M2,r];by_cases H:B.1∈mp.evenBilBlocks
    · simp only[dP H];by_cases h0:c.refl ⟨B.1,H⟩=0
      · simp[h0,G]
      · simp only[iN h0];obtain⟨b1,bb⟩:=F1 H;have cf : ¬Odd #B.1:=not_odd_iff_even.mpr bb
        obtain⟨ad,_,be,b0⟩:=bq q ⟨B.1,H⟩;obtain⟨_,an,_⟩:=bY (mp.5 B.1 b1).2
        simp only[zS,dT3 b1,↓reduceIte,cf] at G ⊢;rw[be];exact⟨an (an ad G.1) ad,by
         rw[dM,dM,b0,G.2];norm_num⟩
    · simp[dif_neg H,G]
  · rw[uW,uW,c6,c7];simp only[qL,uW,jM,mS2,sU];congr 1
    have c1:(qH (qF O c.perm.1 fun B=>(c.perm.2 B).1)).1 *yP mp.1 M *(qH
     (qF O c.perm.1 fun B=>(c.perm.2 B).1)).1ᴴ =yP mp.1 M1:=a1 c.perm M
    rw[c5,c1,aa c.refl,bn,N,N]
 have aB:=fun c:qC mp=>fn q mp c (V c) (aA c) fun B U=>by
   let o (D:mp.1):=zZ d (c.perm.1⁻¹ D).1 D.1
    ((c.perm.2 _).1.symm.trans (by simp))
   let F (D:mp.1):MX (zB d D.1) (zB d D.1) CC :=
    r c.refl D *reindex (o D) (o D) (if h:c.perm.1⁻¹ D=B then h▸U else 1) *(r c.refl D)ᴴ
   refine⟨F (c.perm.1 B),?_⟩
   have cj D:r c.refl D*(r c.refl D)ᴴ=1:=by
    dsimp only[r];split_ifs with h1 h2
    · simp
    · rw[(bq q ⟨D.1,h1⟩).2.2.1,(bq q ⟨D.1,h1⟩).2.1]
    · simp
   have h1:(qL mp c).1*af B U*(qL mp c).1ᴴ =yP mp.1 F:=by
    simp only[qL,uW,jM,af];rw[c5,a1 c.perm,aa c.refl,bn,N,N]
   refine h1.trans (kA (yP mp.1) (funext fun D => ?_))
   by_cases Y:D=c.perm.1 B
   · subst Y;simp
   · have hn:c.perm.1⁻¹ D≠B:=fun e=>Y ((aS c.perm.1 D).symm.trans (kA c.perm.1 e))
     have cm:reindex (o D) (o D) (1:MX _ _ CC)=1:=by ext;simp[mA2]
     dsimp only[F];rw[dN hn,dN Y,cm,mO,cj D]
 exact⟨c3,c2,V,aA,aB⟩
private lemma d9 {p} {d : Fin p → ℕ} (l : ∀ i, 1 ≤ d i) (mp : zN d) :
 ∀ c:qC mp,qL mp c∈qQ mp↔c=1:=by
 have o:=mp.2;obtain⟨b2,_,cj,_,an⟩:=bC l mp;let A (a:mp.evenBilBlocks→ZMod 2) :
  (B:mp.1)→MX (zB d B.1) (zB d B.1) CC :=
  fun B=>if h:B.1∈mp.evenBilBlocks then (if a ⟨B.1,h⟩=0 then 1 else ao d B.1) else 1
 have a1:qH (1:eV (zA d))=1 :=uX (xE fun x y=>by simp[qH,mA2];rfl)
 have a2:∀ a,(qH (qK mp a)).1=yP mp.1 (A a) :=b6 l mp
 have ad(c:qC mp):qL mp c∈qQ mp↔c=1:=⟨fun b0=>by
   rw[←sK2,aW l mp] at b0;obtain⟨z,M,hz,hM,c0⟩:=b0;have c3:c.perm=1:=sX (eX fun B=>by
    by_contra b1;obtain⟨_,⟨U,hU,rfl⟩,_,⟨V,hV,rfl⟩,hne⟩:=(bN l B).1
    have N Z:(qL mp c).1*af B Z*(qL mp c).1ᴴ =af B (M B*Z*(M B)ᴴ):=by
     have d0:star z*z=1:=by simp[RCLike.star_def,jK,hz]
     rw[c0,jS,sU,mS2,sU,sS2,d0,oS];dsimp only[af];rw[bn,aZ l o.2.1 (au l o),aZ l o.2.1 (au l o)]
     refine kA (yP mp.1) (funext fun D => ?_)
     by_cases h:D=B;· subst h;simp
     · simp[h,show M D*(M D)ᴴ=1 from yU ((bd fun hb=>(mp.5 D.1 (dT2 hb)).2).1 (hM D))]
    obtain⟨W,_,c7⟩:af B (M B*U*(M B)ᴴ)∈ah (c.perm.1 B) :=N U▸an c B▸⟨_,⟨U,hU,rfl⟩,rfl⟩
    have G:(qL mp c).1ᴴ*(qL mp c).1=1 :=J1 (cj c)
    have h0:(qL mp c).1*(af B U*af B V - af B V*af B U)*(qL mp c).1ᴴ=0:=by
     have H:af (c.perm.1 B) W*af B (M B*V*(M B)ᴴ) =af B (M B*V*(M B)ᴴ)*af (c.perm.1 B) W :=b4 l o b1
      W (M B*V*(M B)ᴴ)
     rw[show af (c.perm.1 B) W=_ from c7,←N U,show af B (M B*V*(M B)ᴴ) =(qL mp c).1*af B
      V*(qL mp c).1ᴴ from (N V).symm] at H
     simp only[Matrix.mul_sub,Matrix.sub_mul,mA] at H ⊢
     rw[←mA (qL mp c).1ᴴ,G,oM2, ←mA (qL mp c).1ᴴ,G,oM2] at H;exact wZ3 H
    have q:=kA (fun X=>(qL mp c).1ᴴ*X*(qL mp c).1) h0
    simp only[mZ,zM] at q;rw[←mA,←mA,G,oM2,mA,G,mO] at q;exact hne q)
   have cm:c.refl=0:=funext fun B=>by
    by_contra hη;have ba:qF o c.perm.1 (fun D=>(c.perm.2 D).1)=1:=by
     refine eX fun x=>(aN l o.2.1 (au l o)).injective
      (funext fun D=>(pR2 o c.perm.1 (fun E=>(c.perm.2 E).1) x D).trans ?_)
     have cf:∀(E:mp.1) (_:E=D) (q:zC d E.1=zC d D.1),
      zZ d E.1 D.1 q (fun j=>x j.1)=(fun i:D.1=>x i.1):=by
      rintro E rfl _;exact sA (zY d E.1) _
     exact cf _ (by rw[c3];rfl) _
    have aA:yP mp.1 (A c.refl)=z•yP mp.1 M:=by simpa[qL,ba,a1,a2] using c0
    obtain⟨J,aB⟩:=F1 B.2;obtain⟨d1,bb⟩:=mp.5 B.1 J;let Bs:mp.1:=⟨B.1,mp.4 J⟩
    have aa(D:mp.1):∃ u v,A c.refl D u v≠0:=⟨fun i=>⟨0,l i.1⟩,(if h:D.1∈mp.evenBilBlocks then
     if c.refl ⟨D.1,h⟩=0 then fun i=>⟨0,l i.1⟩ else zU d D.1 (fun i=>⟨0,l i.1⟩)
      else fun i=>⟨0,l i.1⟩),by
      dsimp only[A];split_ifs<;>simp[ao,
       show ∀ x,zU d D.1 (zU d D.1 x)=x from fun x=>by
        dsimp only[zU];split_ifs<;>simp]⟩
    choose C F cA using aa;let e:=aN l o.2.1 (au l o)
    let r:CC:=∏ D∈uV.erase Bs,A c.refl D (C D) (F D);let c2:CC:=z*∏ D∈uV.erase Bs,M D (C D) (F D)
    have bt:r≠0:=pN3 fun D _=>cA D
    let w:CC:=r⁻¹*c2;have be:ao d B.1=w•M Bs:=by
     ext u v
     have:=cF (cF aA (e.symm (update C Bs u))) (e.symm (update F Bs v))
     simp only[zE,sA3,qM] at this
     have q:∀ f (D:mp.1),(fun i:D.1=>e.symm f i.1)=f D :=fun f D=>cF (aS e f) D
     simp_rw[q] at this;rw[←mQ _ _ (mU Bs), ←mQ _ _ (mU Bs),uS,uS] at this
     have p1:∏ D∈uV.erase Bs,A c.refl D (update C Bs u D) (update F Bs v D)=r :=pC rfl fun D hD=>by
       simp[uN (nM hD)]
     have p2:∏ D∈uV.erase Bs,M D (update C Bs u D) (update F Bs v D) =∏ D∈uV.erase Bs,M D (C D) (F
      D) :=
      pC rfl fun D hD=>by simp[uN (nM hD)]
     rw[p1,p2] at this;have c5:A c.refl Bs=ao d B.1:=by simp[A,Bs,B.2,show c.refl B≠0 from hη]
     rw[c5] at this;simp only[sA3,qM,w,c2];exact mul_left_cancel₀ bt (by
      calc
       r*ao d B.1 u v=ao d B.1 u v*r:=xC2 _ _
       _=_:=this
       _=r*(r⁻¹*(z*∏ D∈uV.erase Bs,M D (C D) (F D)) *M Bs u v):=by rw[←aX r,←aX r,mI3 bt,oX];ring)
    obtain⟨⟨_,c6⟩,_,_,hRdet⟩:=bq l B;have K:=hM Bs
    simp only[Bs,zS,dT3 J,↓reduceIte,not_odd_iff_even.mpr aB] at K;have cB:w*w=1:=by
     have q:(w•M Bs)ᵀ*zP d B.1*(w•M Bs)=zP d B.1 :=be▸c6
     rw[tS,sU,sU,mS2,sS2,show (M Bs)ᵀ*zP d B.1*M Bs=zP d B.1 from K.1.2] at q
     let P:zB d B.1:=fun i=>⟨0,l i.1⟩
     let Y:zB d B.1:=fun i=>⟨1,by rw[bb i.1 i.2];omega⟩
     have hv:=cF (cF q P) Y;have c4:zP d B.1 P Y=1:=pO fun _ _=>by simp[P,Y]
     simpa[c4] using hv
    have ab:=kA Matrix.det be;have ac:card (zB d B.1)=2*2^(#B.1-1):=by
     have O:card (zB d B.1)=2 ^ #B.1:=by
      simp only[zB,card_pi,kF];exact(pC rfl fun i _=>bb i.1 i.2).trans (by simp)
     rw[O];cases c' : #B.1<;>[omega;simp[pow_succ']]
    rw[hRdet,det_smul,ac,K.2,xO,pow_mul,sq,cB,one_pow] at ab;norm_num at ab
   exact cX cm c3,
   fun O=>by rw[O,b2];exact(qQ mp).one_mem⟩
 exact ad
private lemma fq {p} {d : Fin p → ℕ} (A : ∀ i, 1 ≤ d i)
 (mp : zN d) (c : MG (zA d) CC)
 (E : c.1 ∈ UG (zA d) CC)
 (D : ∀ B : mp.1, ∀ X ∈ ah B, c.1 * X * c.1ᴴ ∈ ah B)
 (_hbl_inj : ∀ (B : mp.1) {X Y : MX (zB d B.1) (zB d B.1) CC}, af B X = af B Y → X
  = Y) (B : mp.1) :
 ∃ W∈UG (zB d B.1) CC,∀ X∈ax d B.1 (decide (B.1∈mp.3)),W*X*Wᴴ∈ax d B.1 (decide
  (B.1∈mp.3)) ∧
   c.1*af B X*c.1ᴴ=af B (W*X*Wᴴ):=by
 let q:mp.1→Bool:=fun B=>decide (B.1∈mp.3)
 have H:q B=true→∀ i∈B.1,d i=2:=fun O =>(mp.5 B.1 (dT2 O)).2
 have hφ:∀ X∈ax d B.1 (q B),∃ Y∈ax d B.1 (q B),c.1*af B X*c.1ᴴ=af B Y:=fun X hX=>by
  obtain⟨Y,o,e⟩:=D B _ ⟨X,hX,rfl⟩;exact⟨Y,o,e.symm⟩
 obtain⟨S,J,r⟩:=d5 A mp c.1 E B B;obtain⟨a,hα⟩:=cu A H (Q:=Sᴴ*S) fun X hX=>by
   obtain⟨Y,o,e⟩:=hφ X hX;have C:=r e;have G:X*(S)ᴴ=(S)ᴴ*Y:=by
    have:=kA Matrix.conjTranspose C
    simp only[jM,hX.1,o.1,mN2,nM2] at this;exact neg_inj.mp this
   rw[mA,C,←mA,←G,mA]
 obtain⟨P,l,F⟩:∃ u v,S u v≠0:=by by_contra h;exact J (xE fun u v=>nN3 fun n=>h ⟨u,v,n⟩)
 have hαv:a=((∑ w,normSq (S w l):RR):CC):=by
  simpa[mP3,conjTranspose_apply,RCLike.star_def,jK,nS,rU] using (cF (cF hα l) l).symm
 have hαp:0<∑ w,normSq (S w l):=lL (qP.mpr F) (sL3 (f:=fun w=>normSq (S w l)) (fun _ _=>qN _) (mU
  P))
 let t:CC:=(sqrt (∑ w,normSq (S w l)):CC)⁻¹;let W:=t•S;have z:W∈UG (zB d B.1) CC:=J2 (by
  have K:t*(star t*a)=1:=by
   rw[←aX,xC2 t (star t)];simp only[t,hαv,rD,Complex.conj_inv,jR]
   rw[←mul_inv,←ofReal_mul,←sq,sq_sqrt hαp.le,iV (ofReal_ne_zero.mpr hαp.ne')]
  change Wᴴ*W=1;rw[jS,sX2,xS2,hα,sS2,sS2,show star t*t*a=1 by rw[xC2 (star t) t,aX];exact K,oS])
 refine⟨W,z,fun X hX => ?_⟩
 obtain⟨Y,o,e⟩:=hφ X hX;have y:W*X*Wᴴ=Y:=by
  have M:W*X=Y*W:=by dsimp only[W];rw[sX2,xS2,r e]
  have N:W*Wᴴ=1:=yU z;rw[M,mA,N,mO]
 exact⟨y▸o,y▸e⟩
private lemma fs {p} {d : Fin p → ℕ} (u : ∀ i, 1 ≤ d i)
 (mp : zN d) (z : MG (zA d) CC)
 (B : mp.1) (W : MX (zB d B.1) (zB d B.1) CC)
 (q : W ∈ UG (zB d B.1) CC)
 (r : ∀ X ∈ ax d B.1 (decide (B.1 ∈ mp.3)), W * X * Wᴴ ∈ ax d B.1 (decide (B.1 ∈
  mp.3)) ∧ z.1 * af B X * z.1ᴴ = af B (W * X * Wᴴ)) :
 ∃(e:ZMod 2) (M:MX (zB d B.1) (zB d B.1) CC),(B.1∉mp.evenBilBlocks→e=0)
  ∧M∈zS d B.1 (decide (B.1∈mp.3)) ∧
  let R:=if e=0 then (1:MX (zB d B.1) (zB d B.1) CC)
   else ao d B.1
  ∀ X∈ax d B.1 (decide (B.1∈mp.3)),z.1*af B X*z.1ᴴ =af B ((R*M)*X*(R*M)ᴴ):=by
 let G:mp.1→Bool:=fun C=>decide (C.1∈mp.3)
 have v:∀(c:CC),‖c‖=1 →∀ X:MX (zB d B.1) (zB d B.1) CC,(c•W)*X*(c•W)ᴴ =
  W*X*Wᴴ:=fun c hc X=>by
  rw[jS,xS2,sX2,sX2,sS2,xC2 (star c),rD,kJ,nS,ofReal_eq_one.mpr (by rw[hc,one_pow]),oS]
 by_cases l:B.1∈mp.3
 · have P:G B=true:=dT3 l;have H:=(mp.5 B.1 l).2;let J:=zP d B.1
   obtain⟨K,_,_,D⟩:=bW (d:=d) (B:=B.1) H
   let Ji:MX (zB d B.1) (zB d B.1) CC:=((-1:CC) ^ #B.1)•J
   have U:Ji*J=1:=by dsimp only[Ji,J];rw[sU,D,sS2,←mul_pow];norm_num
   have A:J*Ji=1:=by dsimp only[Ji,J];rw[mS2,D,sS2,←mul_pow];norm_num
   have O:Wᴴ*W=1:=J1 q;have a1:W*Wᴴ=1:=yU q
   obtain⟨a,hβ⟩:=cu u ((fun hb=>(mp.5 B.1 (dT2 hb)).2)) (Q:=Ji*(Wᵀ*J*W)) fun X hX=>by
     have h1:(W*X*Wᴴ)ᵀ*J = -(J*(W*X*Wᴴ)) :=nL ((r X hX).1.2.2 P)
     have h2:Xᵀ*J = -(J*X):=nL (hX.2.2 P)
     have b0:Wᵀ*Wᴴᵀ=1:=by simpa[←Matrix.transpose_mul] using kA Matrix.transpose O
     have E:=kA (fun Z=>Ji*(Wᵀ*Z*W)) h1
     simp only[tM,mN2,nM2,mA] at E;rw[←mA Wᵀ Wᴴᵀ,b0,oM2,O,mO] at E
     have h4:Xᵀ*(Wᵀ*(J*W)) = -(Wᵀ*(J*(W*X))):=by
      have h:=kA (J * ·) E;simp only[mN2,←mA,A,oM2] at h;simpa only[mA] using h
     have h5:Ji*(Wᵀ*J*W)*X = -(Ji*(Xᵀ*(Wᵀ*(J*W)))) :=by simp only[mA];rw[h4,mN2,gN]
     have a2:X*J = -(J*Xᵀ):=by
      have h:=kA (fun M=>Ji*M*J) h2
      simp only[mA,mN2,nM2] at h;rw[←mA Ji J,U,oM2] at h;dsimp only[Ji,J] at h;rw[D] at h
      rw[sX2,xS2,mO,xS2,sS2,←mul_pow] at h;norm_num at h;exact neg_eq_iff_eq_neg.mp h.symm
     rw[h5];dsimp only[Ji];simp only[xS2,sX2,←gS];exact kA _ (by rw[←mA X J,a2,nM2];simp only[mA])
   have N:Wᵀ*J*W=a•J:=by simpa[←mA,A,mS2] using kA (J * ·) hβ
   have hβ1 : ‖a‖=1:=by
    have ad:Wᵀ*J*W∈UG (zB d B.1) CC :=mM _ (mM _ (J2 (by
      change W.transposeᴴ*Wᵀ=1;have ht:W.transposeᴴ=Wᴴᵀ :=xE fun _ _=>rfl
      rw[ht,←tM,a1,tO])) K) q
    have hβJ:(a•J)ᴴ*(a•J)=1 :=J1 (N▸ad);have ab:Jᴴ*J=1:=J1 K
    rw[jS,sX2,xS2,ab,sS2,rD,jK,←ofReal_pow] at hβJ
    have:=cF (cF hβJ (fun i=>⟨0,u i.1⟩)) (fun i=>⟨0,u i.1⟩)
    simp only[sA3,oE,qM,xO,ofReal_eq_one] at this;nlinarith[nG a]
   let c:CC:=Complex.exp (((-(arg a/2):RR):CC)*I);have o : ‖c‖=1:=nI _;have b2:c*c*a=1:=by
    have b1:Complex.exp ((arg a:CC)*I)=a:=by simpa[hβ1] using nA a
    rw[←b1,←eP,←eP,show (((-(arg a/2):RR):CC) *I+(-(arg a/2):RR)*I)+arg a*I=0 by
     push_cast;ring,cX0]
   let V:=c•W;have y:V∈zQ d B.1:=⟨aU o q,by
    change(c•W)ᵀ*J*(c•W)=J;rw[tS,sX2,sX2,xS2,N,sS2,sS2,b2,oS]⟩
   by_cases w:Odd #B.1
   · refine⟨0,V,fun _=>rfl,by
      rw[zS,iP (dT3 l),iP w];exact y,fun X hX => ?_⟩
     simp only[↓reduceIte,oM2,V];rw[v c o,(r X hX).2]
   · have F:B.1∈mp.evenBilBlocks:=F2 ⟨l,not_odd_iff_even.mp w⟩
     have ac:J.det≠0:=fun hz=>by have:=kA Matrix.det A;simp[hz] at this
     have Y:V.det=1∨V.det = -1:=sq_eq_one_iff.mp (rX ac (by
      have:=kA Matrix.det y.2
      rw[dM,dM,det_transpose] at this;linear_combination this))
     rcases Y with be|aa
     · exact⟨0,V,fun _=>rfl,by
        rw[zS,iP (dT3 l),iN w];exact⟨y,be⟩,
        fun X hX=>by simp only[↓reduceIte,oM2,V];rw[v c o,(r X hX).2]⟩
     · obtain⟨aA,an,_,aB⟩:=bq u ⟨B.1,F⟩;refine⟨1,ao d B.1*V,fun h=>fE (h F),?_,fun X hX => ?_⟩
       · rw[zS,iP (dT3 l),iN w];exact⟨(bY H).2.1 aA y,by rw[dM,aB,aa];norm_num⟩
       · simp only[nO,↓reduceIte,←mA,an,oM2,V];rw[v c o,(r X hX).2]
 · have c3:G B=false:=dF2 l;have bt : ‖W.det‖=1:=by
    have h:=kA (fun M=>‖M.det‖) (show Wᴴ*W=1 from J1 q)
    simp only[dM,det_conjTranspose,dO,norm_mul,rD,RCLike.norm_conj,norm_one,←sq] at h
    nlinarith[nG W.det]
   let m:ℕ:=card (zB d B.1);have c2:(m:RR)≠0:=Z2 (@card_ne_zero _ _ ⟨fun i=>⟨0,u i.1⟩⟩)
   let c:CC:=Complex.exp (((-(arg W.det/m):RR):CC)*I);have o : ‖c‖=1:=nI _;have ba:c^m*W.det=1:=by
    have bb:Complex.exp ((arg W.det:CC)*I)=W.det:=by simpa[bt] using nA W.det
    have c0:(m:CC)*(((-(arg W.det/m):RR):CC)*I) +arg W.det*I=0:=by
     have c1:(m:CC)≠0:=ofReal_ne_zero.mpr c2;push_cast;field_simp[c1];ring
    calc
     c^m*W.det=Complex.exp ((m:CC) *(((-(arg W.det/m):RR):CC)*I)) *
      Complex.exp ((arg W.det:CC)*I):=by rw[Complex.exp_nat_mul,bb]
     _=1:=by rw[←eP,c0,cX0]
   refine⟨0,c•W,fun _=>rfl,?_,fun X hX=>by simp only[↓reduceIte,oM2];rw[v c o,(r X hX).2]⟩
   rw[zS,iN (by simp[l])];exact⟨aU o q,by rw[det_smul,ba]⟩
/-- Split exact normalizer of `connectedOvergroup`. -/
theorem normalizer_split_exact {p : ℕ} {d : Fin p → ℕ} (hd : ∀ i, 1 ≤ d i)
    (mp : MarkedPartition d) :
    componentElem mp 1 = 1 ∧
    (∀ a b : ComponentGroup mp,
      componentElem mp (a * b) = componentElem mp a * componentElem mp b) ∧
    (∀ c : ComponentGroup mp,
      (componentElem mp c).1 ∈ unitaryGroup (TensorIdx d) ℂ ∧
      ∀ h ∈ connectedOvergroup mp,
        componentElem mp c * h * (componentElem mp c)⁻¹ ∈ connectedOvergroup mp) ∧
    (∀ g : GeneralLinearGroup (TensorIdx d) ℂ,
      g.1 ∈ unitaryGroup (TensorIdx d) ℂ →
      (∀ h ∈ connectedOvergroup mp, g * h * g⁻¹ ∈ connectedOvergroup mp) →
      ∃! c : ComponentGroup mp, (componentElem mp c)⁻¹ * g ∈ connectedOvergroup mp) := by
 have w:=mp.2;obtain⟨P,D,cf,a2,ad⟩:=bC hd mp;have ac:=d9 hd mp
 refine⟨P,D,fun c=>⟨cf c,a2 c⟩,fun g cm aa => ?_⟩
 have b1:∀ M E:qC mp,(qL mp M)⁻¹*g∈qQ mp ->
  (qL mp E)⁻¹*g∈qQ mp->M=E:=fun M E F N=>by
  have an:(qL mp E)⁻¹*qL mp M∈qQ mp:=by
   simpa[aX] using (qQ mp).mul_mem N ((qQ mp).inv_mem F)
  have c0:(qL mp E)⁻¹=qL mp E⁻¹ :=iL2 (by rw[<-D,vC,P]);rw[c0,<-D,ac] at an
  exact(inv_mul_eq_one.mp an).symm
 obtain⟨o,⟨hσ_id,hσ_aut⟩,_⟩:=d6 hd cm aa;let cσ:qC mp:=⟨0,⟨o,hσ_aut⟩⟩
 let q:MG (zA d) CC:=(qL mp cσ)⁻¹*g
 have O(c:qC mp):(qL mp c)⁻¹=qL mp c⁻¹:=iL2 (by
  rw[<-D,vC,P])
 have H:q.1∈UG (zA d) CC:=by
  change((qL mp cσ)⁻¹*g).1∈_;rw[O,uW];exact mM _ (cf _) cm
 have aB:∀ h∈qQ mp,q*h*q⁻¹∈qQ mp :=fun h hh=>by
   have:q*h*q⁻¹=qL mp cσ⁻¹*(g*h*g⁻¹)*(qL mp cσ⁻¹)⁻¹:=by
    simp only[q,iR3,inv_inv,O,aX]
   rw[this];exact a2 cσ⁻¹ _ (aa h hh)
 have a1:∀ B:mp.1,∀ X∈ah B,q.1*X*q.1ᴴ∈ah B:=fun B X hX=>by
  have F:g.1*X*g.1ᴴ∈ah (o B):=hσ_id B▸⟨X,hX,rfl⟩
  have N:(qL mp cσ⁻¹).1*(g.1*X*g.1ᴴ) *(qL mp cσ⁻¹).1ᴴ∈ah (cσ⁻¹.perm.1 (o B))
   :=ad cσ⁻¹ (o B)▸⟨_,F,rfl⟩
  have ep:cσ⁻¹.perm.1 (o B)=B:=sA o B;rw[ep] at N
  have c5:q.1=(qL mp cσ⁻¹).1*g.1:=(by simp[q,O]);simpa[c5,conjTranspose_mul,mA] using N
 let d3:mp.1->Bool:=fun B=>decide (B.1∈mp.3)
 have d1:∀ B:mp.1,d3 B=true->∀ i∈B.1,d i=2 :=fun B h=>(mp.5 B.1 (dT2 h)).2
 let e:=aN hd w.2.1 (au hd w);have ab:∀(B:mp.1) {X Y:MX (zB d B.1) (zB d B.1) CC},
  af B X=af B Y->X=Y:=fun B {X Y} h=>xE fun u v=>by
  let r:(C:mp.1)->zB d C.1:=fun C i=>⟨0,hd i.1⟩
  have hv:=cF (cF h (e.symm (update r B u))) (e.symm (update r B v))
  have J(Z:MX (zB d B.1) (zB d B.1) CC):af B Z (e.symm (update r B u)) (e.symm (update r
   B v))=Z u v:=by
    simp only[af,zE];rw[<-mQ _ _ (mU B),dP rfl,pO fun C hC=>by
      have G:=nM hC
      have V:(fun i:C.1=>e.symm (update r B u) i.1)=r C :=(cF (aS e (update r B u)) C).trans (uN G _
       _)
      have r2:(fun i:C.1=>e.symm (update r B v) i.1)=r C :=(cF (aS e (update r B v)) C).trans (uN G
       _ _)
      simp[dif_neg G,V,r2],xO]
    have V:(fun i:B.1=>e.symm (update r B u) i.1)=u :=(cF (aS e (update r B u)) B).trans (uS B u r)
    have r2:(fun i:B.1=>e.symm (update r B v) i.1)=v :=(cF (aS e (update r B v)) B).trans (uS B v r)
    rw[V,r2]
  rwa [J,J] at hv
 have bb:=J1 H;have cj:=yU H;have ba:=fq hd mp q H a1 ab
 have b0:=fun B:mp.1 =>let⟨W,hWu,hW⟩:=ba B;fs hd mp q B W hWu hW
 choose εf Mf hε0 hMf hconjB using b0
 let l:mp.evenBilBlocks->ZMod 2:=fun B=>εf ⟨B.1,mp.4 (F1 B.2).1⟩
 let Rf:(B:mp.1)->MX (zB d B.1) (zB d B.1) CC :=
  fun B=>if εf B=0 then 1 else ao d B.1
 have eb B:Rf B∈UG (zB d B.1) CC:=by
  by_cases h:εf B=0
  · simp[Rf,h]
  · have J:B.1∈mp.evenBilBlocks:=bK fun G=>h (hε0 B G)
    simpa[Rf,h] using (bq hd ⟨B.1,J⟩).1.1
 have c4:(qH (qK mp l)).1=yP mp.1 Rf :=(b6 hd mp l).trans (by
   congr 1;funext B;by_cases h:B.1∈mp.evenBilBlocks<;>simp[Rf,l,h,hε0 B])
 let Vf:(B:mp.1)->MX (zB d B.1) (zB d B.1) CC:=fun B=>Rf B*Mf B
 have ea B:Mf B∈UG (zB d B.1) CC:=(bd (d1 B)).1 (hMf B)
 have c7 B:Vf B∈UG (zB d B.1) CC:=mM _ (eb B) (ea B)
 let K:MX (zA d) (zA d) CC:=yP mp.1 Vf
 have U:K∈UG (zA d) CC :=bz hd w.2.1 (au hd w) c7
 have aA(B:mp.1) (X:MX (zB d B.1) (zB d B.1) CC):K*af B X*Kᴴ=af B (Vf B*X*(Vf
  B)ᴴ):=by
   change yP mp.1 Vf*yP mp.1 _*(yP mp.1 Vf)ᴴ=_
   rw[bn,aZ hd w.2.1 (au hd w),aZ hd w.2.1 (au hd w)];congr 1;funext C;by_cases h:C=B
   · subst h;simp
   · have ef:Vf C*(Vf C)ᴴ=1:=yU (c7 C);simp[h,ef]
 obtain⟨z,hz⟩:=dY hd (Q:=Kᴴ*q.1) fun j A dm c6=>by
  by_cases d0:j∈zH d
  · obtain⟨B,dw,cB⟩:=yB (w.2.2▸d0);let Bs:mp.1:=⟨B,dw⟩;have c3:=dV w Bs ⟨j,cB⟩ A
    have eg:=cs (d1 Bs) ⟨j,cB⟩ dm c6
    have er:q.1*af Bs _*q.1ᴴ =K*af Bs _*Kᴴ :=(hconjB Bs _ eg).trans (aA Bs _).symm;rw[c3]
    have be:q.1ᴴ*q.1=1:=bb;have e1:Kᴴ*K=1:=J1 U
    calc
     Kᴴ*q.1*af Bs _ = Kᴴ*(q.1*af Bs _*q.1ᴴ)*q.1:=by
      simp only[mA];rw[be,mO]
     _=af Bs _*(Kᴴ*q.1):=by rw[er];simp only[<-mA];rw[e1,oM2]
  · have F:d j=1:=by
     simp only[zH,mF,mU,tA2] at d0
     have:=hd j;omega
    have d4:A=0:=xE fun a b=>by
     have:a=b:=fX (by omega);subst this
     have hu:(uV:FS (Fin (d j)))={a} :=fE2 fun c=>by simp[fX2];omega
     simpa[trace,hu] using c6
    have h0:ag j A=0 :=xE fun x y=>pY (mU j) (by simp[d4])
    simp[h0]
 have eA : ‖z‖=1:=by
  have b2:Kᴴ∈UG (zA d) CC :=J2 (by
    change Kᴴᴴ*Kᴴ=1;rw[jJ];exact yU U)
  have d2:(z•(1:MX (zA d) (zA d) CC))ᴴ *(z•(1:MX (zA d) (zA d) CC))=1
   :=J1 (hz▸mM _ b2 H)
  rw[jS,jO,sX2,xS2,oM2,sS2,rD,jK,<-ofReal_pow] at d2
  have:=cF (cF d2 (fun i=>⟨0,hd i⟩)) (fun i=>⟨0,hd i⟩)
  simp only[sA3,oE,qM,xO,ofReal_eq_one] at this;nlinarith[nG z]
 let cη:qC mp:=⟨l,1⟩;have hcη:qL mp cη=qH (qK mp l):=by
  have F:qF (d:=d) w (1:eV mp.1) (fun _=>rfl)=1 :=eX fun x=>(aN hd w.2.1 (au hd
   w)).injective
    (funext fun B=>by
     exact(pR2 w (1:eV mp.1) (fun _=>rfl) x B).trans
      ((zY d B.1).symm_apply_apply fun j:B.1=>x j.1))
  have ev:qH (1:eV (zA d))=1 :=uX (xE fun x y=>by simp[qH,mA2];rfl)
  simp[qL,cη,F,ev]
 have cA:(qL mp cη)⁻¹*q∈qQ mp:=by
  rw[<-sK2,aW hd mp];refine⟨z,Mf,eA,hMf,?_⟩
  have bt:q.1=z•K:=by
   have e0:K*Kᴴ=1:=yU U;have h:=kA (K * ·) hz
   rwa [<-mA,e0,oM2,xS2,mO] at h
  have e2:K=(qL mp cη).1*yP mp.1 Mf:=by rw[hcη,c4,aZ hd w.2.1 (au hd w)]
  simp[bt,e2,<-mA]
 refine⟨cσ*cη,?_,fun c' ek=>b1 c' (cσ*cη) ek ?_⟩
 · dsimp only;rw[D,iR3,aX];exact cA
 · rw[D,iR3,aX];exact cA
private def aq {p : ℕ} (d : Fin p → ℕ) :zN d where
 blocks:=(zH d).image fun i=>{i}
 isPartition:=⟨fun B hB=>by obtain⟨i,_,rfl⟩:=I1 hB;simp,fun A hA B hB h=>by
   obtain⟨i,_,rfl⟩:=I1 hA;obtain⟨j,_,rfl⟩:=I1 hB;exact disjoint_singleton.mpr fun e=>h (e▸rfl),
  by ext i;simp⟩
 bilBlocks:=∅
 bil_subset:=qB _
 bil_valid:=fun _ h=>fE (nE2 _ h)
private lemma cw {p} {d : Fin p → ℕ} (F : 1 ≤ p) (v : ∀ i, 1 ≤ d i) : zF
 d=qQ (aq d) :=
 lT (b3 v (aq d)).2.2 fun g l=>by
  change g∈(qQ (aq d):Set _) at l;rw[aW v (aq d)] at l;obtain⟨z,M,H,E,A⟩:=l
  let c:Fin p:=⟨0,F⟩;let V:(i:Fin p)→MX (Fin (d i)) (Fin (d i)) CC:=fun i =>
   if hi:i∈zH d then of fun a b =>
     M ⟨{i},iG _ hi⟩ (fun j=>Fin.cast (by rw[S1 j.2]) a) (fun j=>Fin.cast (by rw[S1 j.2]) b)
   else 1
  have q i:V i∈UG (Fin (d i)) CC:=by
   dsimp only[V];split_ifs with hi
   · let eq:Fin (d i)≃zB d {i} :=
      ⟨fun a j=>Fin.cast (by rw[S1 j.2]) a,fun u=>u ⟨i,mG i⟩,fun _=>rfl,
       fun u=>funext fun⟨j,o⟩=>by cases S1 o;rfl⟩
     exact J2 (xE fun a b=>by
      have r:=cF (cF (J1 (E ⟨{i},iG _ hi⟩).1) (eq a)) (eq b);rw[mP3,←eq.sum_comp] at r
      simpa[sT,mP3,conjTranspose_apply,mA2,eq,funext_iff] using r)
   · exact qO _
  refine⟨fun i=>if i=c then z•V i else V i,fun i=>by
   dsimp only;split_ifs;exacts[aU H (q i),q i],?_⟩
  rw[A];ext x y;simp only[sA3,qM,zE,zD]
  rw[←mQ univ _ (mU c),iP rfl,sA3,qM,aX];congr 1;have G:V c (x c) (y c)*∏ i∈uV.erase c,
   (if i=c then z•V i else V i) (x i) (y i)=∏ i:Fin p,V i (x i) (y i):=by
   conv_rhs=>rw[←mQ univ _ (mU c)]
   exact kA (V c (x c) (y c) * ·) (pC rfl fun i hi=>by
    rw[iN (nM hi)])
  rw[G,←pF2 univ (· ∈ zH d),pO (s:=uV.filter (· ∉ zH d)) fun i hi=>by
    have w:=(F1 hi).2;have C:x i=y i:=fX (by
     simp only[zH,mF,mU,tA2] at w
     have:=(x i).2;have:=(y i).2;omega)
    simp[V,w,C],xO]
  trans ∏ i∈zH d,V i (x i) (y i)
  swap;· exact(pC (fE2 fun _=>by simp) fun _ _=>rfl).symm
  symm;exact prod_bij (fun i hi=>(⟨{i},iG _ hi⟩:(aq d).blocks)) (fun _ _=>mU _)
   (fun _ _ _ _ h=>sJ2 (kA Subtype.val h))
   (fun⟨B,D⟩ _=>let⟨i,hi,e⟩:=I1 D;⟨i,hi,sX e⟩)
   (fun i hi=>by
    simp only[V,dP hi,fA]
    congr 1<;>(ext ⟨j,o⟩;cases S1 o;rfl))
/-- Full classification of compact overgroups. -/
theorem compact_overgroup_classification {p : ℕ} {d : Fin p → ℕ} (hp : 1 ≤ p)
    (hd : ∀ i, 1 ≤ d i) :
    (∀ dat : OvergroupDatum d,
      IsCompactOvergroup d (classifiedOvergroup dat) ∧
      (∀ g ∈ classifiedOvergroup dat, g.1 ∈ unitaryGroup (TensorIdx d) ℂ) ∧
      (classifiedOvergroup dat : Set (GeneralLinearGroup (TensorIdx d) ℂ)) =
        {g | ∃ c ∈ dat.2, (componentElem dat.1 c)⁻¹ * g ∈ connectedOvergroup dat.1} ∧
      glIdentityComponent (classifiedOvergroup dat) = (connectedOvergroup dat.1 : Set _) ∧
      (∀ c : ComponentGroup dat.1, componentElem dat.1 c ∈ classifiedOvergroup dat ↔ c ∈ dat.2)) ∧
    Function.Injective (fun dat : OvergroupDatum d => classifiedOvergroup dat) ∧
    (∀ G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ),
      IsCompactOvergroup d G → ∃! dat : OvergroupDatum d, G = classifiedOvergroup dat) ∧
    Set.Finite {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) |
      IsCompactOvergroup d G} ∧
    Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) |
      IsCompactOvergroup d G} =
      ∑ mp : MarkedPartition d, Fintype.card (Subgroup (ComponentGroup mp)) := by
 have y:∀ dat:OD d,zG d (qS dat) /\(∀ g∈qS
  dat,g.1∈UG _ CC) /\(qS dat:Set _) ={g | ∃ c∈dat.2,(qL dat.1
  c)⁻¹*g∈qQ dat.1} /\xG (qS
  dat)=(qQ dat.1:Set _) /\
  ∀ c,qL dat.1 c∈qS dat↔c∈dat.2:=fun⟨mp,H⟩=>by
  obtain⟨q,v,ef,V,_⟩:=bC hd mp;have P:=d9 hd mp;obtain⟨eb,D⟩:=b3 hd mp
  have E c:(qL mp c)⁻¹=qL mp c⁻¹:=iL2 (by rw[<-v,vC,q])
  let S:SG (MG (zA d) CC) :=
   {
    carrier:={g | ∃ c∈H,(qL mp c)⁻¹*g∈qQ mp}
    one_mem':=⟨1,H.one_mem,by simp[q,(qQ mp).one_mem]⟩
    mul_mem':=fun{g1 g2} ⟨c1,hc1q,h1q⟩ ⟨c2,hc2,h2q⟩ =>
     ⟨c1*c2,H.mul_mem hc1q hc2,by
      have X:=V c2⁻¹ _ h1q
      have w:(qL mp (c1*c2))⁻¹*(g1*g2) =(qL mp c2⁻¹*((qL mp
       c1)⁻¹*g1) *
        (qL mp c2⁻¹)⁻¹)*((qL mp c2)⁻¹*g2):=by
       rw[v,iR3,E c2];simp only[aX,inv_mul_cancel_left]
      rw[w];exact(qQ mp).mul_mem X h2q⟩
    inv_mem':=fun{g} ⟨c,hc,h⟩=>⟨c⁻¹,H.inv_mem hc,by
     have X:=V c _ ((qQ mp).inv_mem h);have w:(qL mp c⁻¹)⁻¹*g⁻¹ =
      qL mp c*((qL mp c)⁻¹*g)⁻¹*(qL mp c)⁻¹:=by
      simp only[E,inv_inv];group
     rwa [w]⟩}
  have an:qS ⟨mp,H⟩=S:=lT (sup_le (fun h u=>⟨1,H.one_mem,by simpa[q] using u⟩)
    ((cL3 S).mpr (by
     rintro _ ⟨c,hc,rfl⟩;exact⟨c,hc,by simp[(qQ mp).one_mem]⟩)))
   (fun g ⟨c,hc,hg⟩=>by
    have b2:qL mp c∈qS ⟨mp,H⟩ :=Subgroup.mem_sup_right (sC4 ⟨c,hc,rfl⟩)
    have be:(qL mp c)⁻¹*g∈qS ⟨mp,H⟩ :=Subgroup.mem_sup_left hg
    simpa using (qS ⟨mp,H⟩).mul_mem b2 be)
  have A:(qS ⟨mp,H⟩:Set (MG (zA d) CC))=(S:Set _) :=kA SetLike.coe an
  have c4:IK (qS ⟨mp,H⟩:Set (MG (zA d) CC)):=by
   have b0:(qS ⟨mp,H⟩:Set _) =
    ⋃ c:H,(fun h=>qL mp c.1*h) '' (qQ mp:Set _):=by
    rw[A];ext g;simp only[iU3,Set.mem_image];constructor
    · rintro⟨c,hc,hg⟩;exact⟨⟨c,hc⟩,(qL mp c)⁻¹*g,hg,by group⟩
    · rintro⟨⟨c,hc⟩,h,u,rfl⟩;exact⟨c,hc,by simpa using u⟩
   rw[b0];exact isCompact_iUnion fun c=>D.1.image (cK.mul cI)
  have l:zG d (qS ⟨mp,H⟩) :=⟨c4,D.2.trans lS⟩
  have aB c:qL mp c∈qS ⟨mp,H⟩↔c∈H:=by
   rw[<-sK2,A];refine⟨fun⟨c',d4,h⟩ => ?_,fun hc=>⟨c,hc,by simp[(qQ mp).one_mem]⟩⟩
   rw[E,<-v,P] at h;exact(inv_mul_eq_one.mp h)▸d4
  have e0:xG (qS ⟨mp,H⟩)=(qQ mp:Set _):=by
   apply Set.Subset.antisymm
   · let W:Set (MG (zA d) CC) :=
      ⋃ c : {c:qC mp // c∈H/\c≠1},(fun h=>qL mp c.1*h) '' (qQ
       mp:Set _)
     have d3:IsClosed W:=(isCompact_iUnion fun c =>
      D.1.image (cK.mul cI)).isClosed
     have d1:IsClosed (qQ mp:Set (MG (zA d) CC)):=D.1.isClosed
     have F:DJ (qQ mp:Set _) W:=Set.disjoint_left.mpr fun g hg N=>by
       obtain⟨⟨c,_,ea⟩,h,u,rfl⟩:=iU3.mp N;have dm:qL mp c∈qQ mp:=by
        simpa using (qQ mp).mul_mem hg ((qQ mp).inv_mem u)
       exact ea ((P c).mp dm)
     have Z:xG (qS ⟨mp,H⟩) ⊆
      (qQ mp:Set _)∪W:=fun g hg=>by
      have dw:g∈(S:Set _):=A▸connectedComponentIn_subset _ _ hg;obtain⟨c,hc,r⟩:=dw;by_cases cB:c=1
      · subst cB;left;simpa[q] using r
      · right;exact iU3.mpr ⟨⟨c,hc,cB⟩,_,r,by group⟩
     have bb:IsPreconnected (xG (qS ⟨mp,H⟩))
      :=(isConnected_connectedComponentIn_iff.mpr (qS
      ⟨mp,H⟩).one_mem).isPreconnected
     intro g hg;rcases Z hg with h0|N
     · exact h0
     · exfalso;have o:(1:MG (zA d) CC) ∈
        xG (qS ⟨mp,H⟩) :=
        mem_connectedComponentIn (qS ⟨mp,H⟩).one_mem
       rcases isPreconnected_iff_subset_of_disjoint_closed.mp bb
        _ _ d1 d3 Z (by rw[F.inter_eq,Set.inter_empty]) with hsub | hsub
       · exact fE (Set.disjoint_left.mp F (hsub hg) N)
       · exact fE (Set.disjoint_left.mp F (qQ mp).one_mem (hsub o))
   · exact eb.isConnected.isPreconnected.subset_connectedComponentIn
      (qQ mp).one_mem (fun _ hg=>(lS:qQ mp<=qS
       ⟨mp,H⟩) hg)
  exact⟨l,(automatic_unitarity hd l).1,A,e0,aB⟩
 have J:fJ (fun dat:OD d=>qS dat):=by
  rintro⟨e,H1⟩ ⟨M,H2⟩ w;obtain⟨_,_,_,cf,e1⟩:=y ⟨e,H1⟩;obtain⟨_,_,_,cj,e2⟩:=y ⟨M,H2⟩
  have c0:qQ e=qQ M :=sL (cf.symm.trans ((kA xG
   w).trans cj))
  obtain⟨cm,d2,_⟩:=connected_overgroup_classification hp hd
  have bt:e=M :=(d2 _ (cm e).1 (cm e).2.2.1).unique rfl c0;subst bt
  have c3:H1=H2:=SetLike.ext fun c=>by
   have o:qL e c∈qS ⟨e,H1⟩↔c∈H1:=e1 c
   have z:qL e c∈qS ⟨e,H2⟩↔c∈H2:=e2 c
   have c5:qS ⟨e,H1⟩=qS ⟨e,H2⟩:=w;rw[c5] at o;exact o.symm.trans z
  rw[c3]
 have Y:∀ G:SG (MG (zA d) CC),zG d G->∃ dat:OD d,G=qS dat :=
  fun G l=>by
   have cA:=(automatic_unitarity hd l).1
   obtain⟨G0,O,a2,a1,ab,ac,_,_⟩ :=cartan_vonNeumann_unitary l.1 cA
   have aA:PC (zF d:Set (MG (zA d) CC)) :=(cw hp
    hd)▸((connected_overgroup_classification hp hd).1 (aq d)).2.1
   have ad:zF d<=G0:=fun g hg=>by
    change g∈(G0:Set _);rw[a1];exact aA.isConnected.isPreconnected.subset_connectedComponentIn
     (zF d).one_mem l.2 hg
   obtain⟨mp,C,_⟩:=(connected_overgroup_classification hp hd).2.1 G0 ⟨ab,ad⟩ ac.isConnected
   obtain⟨q,v,_,aa⟩:=normalizer_split_exact hd mp;let H:SG (qC mp) :=
    {
     carrier:={c | qL mp c∈G}
     one_mem':=by change qL mp 1∈G;rw[q];exact G.one_mem
     mul_mem':=fun{a b} o z=>by change qL mp (a*b)∈G;rw[v];exact G.mul_mem o z
     inv_mem':=fun{c} hc=>by
      have:qL mp c⁻¹=(qL mp c)⁻¹ :=(iL2 (by rw[<-v,vC,q])).symm
      change qL mp c⁻¹∈G;rw[this];exact G.inv_mem hc}
   refine⟨⟨mp,H⟩,sL ?_⟩
   rw[(y ⟨mp,H⟩).2.2.1];ext g;constructor
   · intro hg;obtain⟨c,r,_⟩:=aa g (cA g hg) fun h u =>C▸a2 g hg h (C.symm▸u)
     have K:qL mp c∈G:=by
      have o:(qL mp c)⁻¹*g∈G:=O (C.symm▸r);simpa using G.mul_mem hg (G.inv_mem o)
     exact⟨c,K,r⟩
   · rintro⟨c,K,r⟩;have z:(qL mp c)⁻¹*g∈G:=O (C.symm▸r);simpa using G.mul_mem K z
 have c6:∀ G,zG d G->∃! dat:OD d,G=qS dat :=fun G l=>by
   obtain⟨dat,h⟩:=Y G l;exact⟨dat,h,fun d0 h'=>J (h'.symm.trans h)⟩
 let U:OD d≃{G:SG (MG (zA d) CC) //
  zG d G}:=eO
  (fun dat=>⟨qS dat,(y dat).1⟩)
  ⟨fun a b h=>J (kA Subtype.val h),fun⟨G,l⟩=>by obtain⟨dat,h⟩:=Y G l;exact⟨dat,sX h.symm⟩⟩
 have b1:Finite (OD d):=inferInstance
 have c7:Set.Finite {G | zG d G} :=Set.finite_coe_iff.mp (Finite.of_equiv _ U)
 have ba:Nat.card {G | zG d G} =
  ∑ mp:zN d,card (SG (qC mp)):=by
  change Nat.card {G:SG _ // zG d G}=_
  rw[<-Nat.card_congr U,Nat.card_eq_fintype_card,Fintype.card_sigma]
 exact⟨y,J,c6,c7,ba⟩
private lemma cx {p} {d : Fin p → ℕ} (mp : zN d) :qK mp 0=1:=eX fun
 x=>funext fun i=>by change qJ mp 0 x i=x i;unfold qJ;split_ifs<;>rfl
private lemma cy {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i) : ∀ l:List (Fin p), zV d (l.filter fun
 j=>decide (j∈zH d))=zV d l
 | []=>rfl
 | i :: l=>by
  by_cases c:i∈zH d
  · have q:List.filter (fun j=>decide (j∈zH d)) (i :: l) =
     i :: List.filter (fun j=>decide (j∈zH d)) l:=by simp[c]
    rw[q,zV,zV,cy a l]
  · have e:d i=1:=by
     have:=a i
     have : ¬ 2≤d i:=(fun h=>c (F2 ⟨mU i,h⟩));omega
    have o:List.filter (fun j=>decide (j∈zH d)) (i :: l) =
     List.filter (fun j=>decide (j∈zH d)) l:=by simp[c]
    rw[o,zV,e,oX,cy a l]
private lemma ec {p} {d : Fin p → ℕ} (o : ∀ i, 1 ≤ d i) (x : zA d) :∀ l:List (Fin p),
 (let r:=l.filter fun j=>decide (j∈zH d)
  (lE d r (fun k=>x (r.get k))).1) =
 (lE d l (fun k=>x (l.get k))).1
 | []=>rfl
 | i :: l=>by
  have ih:=ec o x l
  have e:∀ m:List (Fin p),(lE d (i :: m) (fun k=>x ((i :: m).get k))).1 =(lE d m (fun k=>x (m.get
   k))).1+zV d m*(x i).1:=fun _=>rfl
  by_cases q:i∈zH d
  · dsimp only
    have y:List.filter (fun j=>decide (j∈zH d)) (i :: l) =i :: List.filter (fun j=>decide
     (j∈zH d)) l :=List.filter_cons_of_pos (dT3 q)
    have h:∀(a c:List (Fin p)),a=c →(lE d a (fun k=>x (a.get k))).1 =
     (lE d c (fun k=>x (c.get k))).1:=by rintro _ _ rfl;rfl
    rw[h _ _ y,e,e,ih,cy o l]
  · have h1:d i=1:=by
     have:=o i
     have : ¬ 2≤d i:=(fun v=>q (F2 ⟨mU i,v⟩));omega
    have u:(x i).1=0:=by have:=(x i).2;omega
    dsimp only
    have w:List.filter (fun j=>decide (j∈zH d)) (i :: l) =List.filter (fun j=>decide
     (j∈zH d)) l :=List.filter_cons_of_neg (by simp[q])
    have h:∀(a c:List (Fin p)),a=c →(lE d a (fun k=>x (a.get k))).1 =
     (lE d c (fun k=>x (c.get k))).1:=by rintro _ _ rfl;rfl
    rw[h _ _ w,e,u,xZ2,dZ,ih]
private lemma br {p} {d : Fin p → ℕ} (h : ∀ i, 1 ≤ d i)
 (B : FS (Fin p)) :zC d (B∩zH d)=zC d B :=
 Finset.prod_subset Finset.inter_subset_left fun i a c=>by
  have:=h i
  have : ¬(2≤d i):=fun e =>c (K2 ⟨a,F2 ⟨mU i,e⟩⟩)
  omega
private lemma bD {p} {d : Fin p → ℕ} (c : ∀ i, 1 ≤ d i)
 (B : FS (Fin p)) :2≤zC d B↔(B∩zH d).Nonempty:=by
 rw[←br c B];constructor
 · intro a;by_contra l;rw[nP2.mp l] at a;simp[zC] at a
 · rintro⟨i,e⟩;have h:2≤d i:=(F1 (K1 e).2).2;change 2≤∏ j∈B∩zH d,d j;rw[←mQ _ _ e]
   have o:1≤∏ j∈(B∩zH d).erase i,d j :=Finset.one_le_prod' fun j _=>c j
   exact le_trans h (Nat.le_mul_of_pos_right _ (by omega))
private lemma ed {p} {d : Fin p → ℕ} (v : ∀ i, 1 ≤ d i) (B : FS (Fin p)) (x : zA d) :
 (zY d (B∩zH d) (fun i=>x i.1)).1 =
  (zY d B (fun i=>x i.1)).1:=by
 have e(C:FS (Fin p)):(zY d C (fun i=>x i.1)).1 =(lE d (C.sort (· ≤ ·)) (fun k=>x
  ((C.sort (· ≤ ·)).get k))).1:=by
  refine kA Fin.val (kA (lE d (C.sort (· ≤ ·))) (funext fun k => ?_))
  exact fX (by
   have w:=sort_get_eq_orderIso C k
   have:∀(j:Fin p) (hj:j=(C.sort (· ≤ ·)).get k),
    (fG (kA d hj) (x j)).1=(x ((C.sort (· ≤ ·)).get k)).1:=by
    rintro _ rfl;rfl
   exact this _ w)
 have q:(B∩zH d).sort (· ≤ ·) =(B.sort (· ≤ ·)).filter (· ∈ zH d):=by
  have y:∀{l:List (Fin p)},l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) :=fun r
   u=>(List.pairwise_and_iff.mpr ⟨r,u⟩).imp fun h=>lt_of_le_of_ne h.1 h.2
  exact List.Perm.eq_of_pairwise (fun _ _ _ _=>lT) (((B∩zH d).pairwise_sort (· ≤ ·)))
   (List.Pairwise.filter _ (B.pairwise_sort (· ≤ ·)))
   ((List.perm_ext_iff_of_nodup ((B∩zH d).sort_nodup (· ≤ ·))
    ((B.sort_nodup (· ≤ ·)).filter (· ∈ zH d))).mpr fun i=>by
     simp[mem_sort,List.mem_filter])
 rw[e,e];have o:∀(a c:List (Fin p)),a=c →(lE d a (fun k=>x (a.get k))).1 =
  (lE d c (fun k=>x (c.get k))).1:=by rintro _ _ rfl;rfl
 exact(o _ _ q).trans (ec v x (B.sort (· ≤ ·)))
private lemma ft {p} {d : Fin p → ℕ} (a : ∀ i, 1 ≤ d i)
 {B1 B2 : FS (Fin p)} (h : zC d B1 = zC d B2) (x : zA d)
 (i : ↥(B2 ∩ zH d)) :
 zZ d B1 B2 h (fun j:B1=>x j.1) ⟨i.1,(K1 i.2).1⟩ =zZ d (B1∩zH d)
  (B2∩zH d) ((br a B1).trans (h.trans (br a B2).symm)) (fun j=>x j.1) i:=by
 set y:=zZ d B1 B2 h (fun j:B1=>x j.1)
 let C1q:=B1∩zH d;let C2q:=B2∩zH d
 have q:zC d C1q=zC d C2q :=(br a B1).trans (h.trans (br a B2).symm)
 let c:zA d:=fun k=>if hk:k∈B2 then y ⟨k,hk⟩ else x k
 have l:(fun j:B2=>c j.1)=y:=funext fun j=>dP j.2
 have o:(fun j:C2q=>c j.1)=fun j:C2q=>y ⟨j.1,(K1 j.2).1⟩ :=funext fun j=>dP (K1 j.2).1
 have e:(fun j:C2q=>y ⟨j.1,(K1 j.2).1⟩) =zZ d C1q C2q q (fun j=>x j.1) :=
  (zY d C2q).injective (fX (by
   rw[←o,ed a B2 c,l];simp only[y,zZ,trans_apply,aS,fG2,Fin.val_cast];exact(ed a B1
    x).symm))
 exact cF e i
private def a7 {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))}
 (c : zL uV P) :zN d where
 blocks:=(P.image fun B=>B∩zH d).filter Finset.Nonempty
 bilBlocks:=∅
 isPartition:=by
  refine⟨fun _ h=>(F1 h).2,fun C1q h1 C2q h2 hne => ?_,?_⟩
  · obtain⟨i,_⟩:=F1 h1;obtain⟨B1,o,rfl⟩:=I1 i;obtain⟨l,_⟩:=F1 h2;obtain⟨B2,q,rfl⟩:=I1 l
    refine D2 fun k u v=>hne ?_
    have e:B1=B2:=bK fun w =>D1 (c.2.1 o q w) (K1 u).1 (K1 v).1
    rw[e]
  · ext k;simp only[mB,mF,mI];refine⟨fun⟨_,⟨⟨_,_,rfl⟩,_⟩,hk⟩=>(K1 hk).2,fun hk => ?_⟩
    obtain⟨B,r,a⟩:=yB (by rw[c.2.2];exact mU k)
    exact⟨B∩zH d,⟨⟨B,r,rfl⟩,⟨k,K2 ⟨a,hk⟩⟩⟩,K2 ⟨a,hk⟩⟩
 bil_subset:=qB _
 bil_valid:=fun _ h=>fE (nE2 _ h)
private def a0 {p} {d : Fin p → ℕ} (mp : zN d) : FS (FS (Fin p)) :=
 mp.1∪(uV\zH d).image fun i=>({i} : FS (Fin p))
private lemma fu {p} {d : Fin p → ℕ} (mp : zN d) (v : mp.3 = ∅) :
 ∃ r:zL uV (a0 mp),a7 r=mp:=by
 have o:∀ B∈mp.1,B⊆zH d:=fun B hB k hk =>mp.2.2.2▸wB ⟨B,hB,hk⟩
 have r:zL uV (a0 mp):=by
  refine⟨?_,?_,?_⟩
  · intro B hB;rcases mW.mp hB with h|h
    · exact mp.2.1 B h
    · obtain⟨i,_,rfl⟩:=I1 h;exact⟨i,mG i⟩
  · intro B1 h1 B2 h2 hne
    rcases mW.mp h1 with c|c<;>rcases mW.mp h2 with e|e
    · exact mp.2.2.1 c e hne
    · obtain⟨i,l,rfl⟩:=I1 e;exact dR2.mpr fun h=>(yD2 l).2 (o _ c h)
    · obtain⟨i,l,rfl⟩:=I1 c;exact Finset.disjoint_singleton_left.mpr fun h=>(yD2 l).2 (o _ e h)
    · obtain⟨i,_,rfl⟩:=I1 c;obtain⟨j,_,rfl⟩:=I1 e;exact disjoint_singleton.mpr fun w=>hne (by rw[w])
  · ext k;simp only[a0,mB,mW,mI,mem_sdiff,mU,tA2,iff_true];by_cases hk:k∈zH d
    · obtain⟨B,hB,y⟩:=yB (mp.2.2.2▸hk);exact⟨B,oL hB,y⟩
    · exact⟨{k},oR ⟨k,hk,rfl⟩,mG k⟩
 have u:∀{a b:zN d},a.blocks=b.blocks → a.bilBlocks=b.bilBlocks → a=b:=fun A D=>mX2 A D
 refine⟨r,u ?_ v.symm⟩
 ext C;simp only[a7,a0,mF,mI,mW,mem_sdiff,mU,tA2];constructor
 · rintro⟨⟨B,hB|⟨i,l,rfl⟩,rfl⟩,hne⟩
   · rwa [inter_eq_left.mpr (o B hB)]
   · obtain⟨k,hk⟩:=hne;obtain⟨rfl,z⟩:=by simpa only[mem_inter,mS] using hk
     exact fE (l z)
 · intro q;exact⟨⟨C,oL q,inter_eq_left.mpr (o C q)⟩,mp.2.1 C q⟩
private lemma b7 {p} {d : Fin p → ℕ} (hp : 1 ≤ p)
 (G : ∀ i, 1 ≤ d i) {P : FS (FS (Fin p))} (J : zL uV P) :
 let mp:=a7 J
 qT d P=qQ mp ∧∀(l:eV P) (E:∀ B:P,zC d (l B).1=zC d
  B.1),∃ o:BA mp,(∀(B1 B2:P),l=swap B1 B2 → o.1=1∨∃ C1q C2q:mp.1,C1q≠C2q∧o.1=swap C1q C2q) ∧
    qH (qF J l E)=qL mp ⟨0,o⟩:=by
 intro mp;have cm:∀{i},i∉zH d→d i=1:=fun{i} hi=>by
  have:=G i
  have : ¬(2≤d i):=fun Z=>hi (F2 ⟨mU i,Z⟩)
  omega
 have ab(C:mp.1):∃! B:P,B.1∩zH d=C.1:=by
  obtain⟨⟨B,d4,d3⟩,hne⟩:=by simpa only[mp,a7,mF,mI] using C.2
  refine⟨⟨B,d4⟩,d3,fun B' hB'=>sX ?_⟩
  obtain⟨k,hk⟩:=hne;have f1:k∈B:=(K1 (d3.symm▸hk)).1;have f2:k∈B'.1:=(K1 (hB'.symm▸hk)).1
  exact bK fun b1 =>D1 (J.2.1 B'.2 d4 b1) f2 f1
 let r:mp.1→P:=fun C=>cH (ab C)
 have F(C:mp.1):(r C).1∩zH d=C.1:=(cQ (ab C)).1;have H:fJ r:=fun C1q C2q h =>
  sX ((F C1q).symm.trans ((kA (fun B:P=>B.1∩zH d) h).trans (F C2q)))
 have aa:∀(B:P),(B.1∩zH d).Nonempty →∃ C:mp.1,r C=B:=fun B hne=>by
  let C:mp.1:=⟨B.1∩zH d,F2
   ⟨I2 ⟨B.1,B.2,rfl⟩,hne⟩⟩
  exact⟨C,((cQ (ab C)).2 B rfl).symm⟩
 let A:∀ B:FS (Fin p),zB d B≃zB d (B∩zH d):=fun B =>
  {
   toFun:=fun u i=>u ⟨i.1,(K1 i.2).1⟩
   invFun:=fun v i =>
    if hi:i.1∈zH d then v ⟨i.1,K2 ⟨i.2,hi⟩⟩
    else ⟨0,by have:=G i.1;omega⟩
   left_inv:=fun u=>funext fun i=>by
    by_cases hi:i.1∈zH d
    · simp[hi]
    · simp only[dN hi];exact fX (by have:=(u i).2;have:=cm hi;omega)
   right_inv:=fun v=>funext fun i=>dP (K1 i.2).2}
 have b0:∀{B} (U V:MX (zB d B) (zB d B) CC),reindex (A B) (A B) (U*V) =
   reindex (A B) (A B) U*reindex (A B) (A B) V:=by
  intro B U V;ext a b;simp[mP3,←(A B).symm.sum_comp]
 have an:∀{B} {U:MX (zB d B) (zB d B) CC},U∈UG (zB d B) CC ↔reindex (A B) (A B) U
  ∈UG (zB d (B∩zH d)) CC:=by
  intro B U;simp only[uJ,sT];have eB:(reindex (A B) (A B) U)ᴴ =reindex (A B) (A B) Uᴴ:=by ext;rfl
  have W:reindex (A B) (A B) (1:MX _ _ CC)=1:=by ext a b;simp[mA2]
  rw[eB,←b0,←W];exact(reindex (A B) (A B)).injective.eq_iff.symm
 have c3:∀{m:ℕ},1≤m→∀{w:CC},‖w‖=1→∃ z:CC,‖z‖=1∧z^m=w:=by
  intro m hm w hw;let z:=Complex.exp (((w.arg/(m:RR):RR):CC)*I);refine⟨z,nI _,?_⟩
  rw[←Complex.exp_nat_mul];have f3:(m:CC)≠0:=Z2 (by omega)
  have O:(m:CC)*(((w.arg/(m:RR):RR):CC)*I) =(w.arg:CC)*I:=by push_cast;field_simp[f3]
  rw[O];simpa[hw] using nA w
 have d0:qT d P=qQ mp:=by
  apply lT
  · refine(cL3 _).mpr ?_
    rintro g ⟨M,ev,cB⟩
    have cA(B:P):∃(z:CC) (N:MX (zB d (B.1∩zH d)) (zB d (B.1∩zH d))
     CC),‖z‖=1∧N∈ds (zB d (B.1∩zH d)) ∧reindex (A B.1) (A B.1) (M B)=z•N:=by
     set U:=reindex (A B.1) (A B.1) (M B);have dw:U∈UG _ CC:=(an.mp (ev B));have eU : ‖U.det‖=1:=by
      have:=kA Matrix.det (J1 dw)
      rw[dM,sT,det_conjTranspose,dO,rD,xC2,kJ,nS] at this
      have hr : ‖U.det‖ ^ 2=1:=(by exact_mod_cast this);nlinarith[nG U.det]
     have f4:1≤card (zB d (B.1∩zH d)):=by
      simp only[zB,card_pi,kF];exact Finset.one_le_prod' fun i _=>G i.1
     obtain⟨z,d2,fr⟩:=c3 f4 eU;have ea:z*star z=1:=by rw[rD,kJ,nS,d2];simp
     refine⟨z,star z•U,d2,⟨aU (by rw[norm_star,d2]) dw,?_⟩,by rw[sS2,ea,oS]⟩
     rw[det_smul,←fr,←mul_pow,xC2 (star z),ea,one_pow]
    choose zf Nf fj cj ep using cA
    have ad:∀ B:P,B.1∩zH d=∅→∀ u v,Nf B u v=1 :=fun B he u v=>by
      have b2:SS (zB d (B.1∩zH d)) :=⟨fun a b=>funext fun i=>fE (nE2 i.1 (he▸i.2))⟩
      have eC:Nf B=diagonal fun _=>Nf B u u :=xE fun a b=>by rw[b2.elim a u,b2.elim b u,dE]
      have e0:=(cj B).2;rw[eC,dD] at e0
      have c4:(uV:FS (zB d (B.1∩zH d)))={u} :=fE2 fun a=>⟨fun _=>S2 (b2.elim a
       u),fun _=>mU a⟩
      rw[b2.elim v u];simpa[c4] using e0
    let z:CC:=∏ B:P,zf B
    let bb:∀ C:mp.1,zB d ((r C).1∩zH d)≃zB d C.1:=fun C =>
     ⟨fun u i=>u ⟨i.1,(F C).symm▸i.2⟩,fun u i=>u ⟨i.1,F C▸i.2⟩,fun _=>rfl,fun _=>rfl⟩
    let K:(C:mp.1)→MX (zB d C.1) (zB d C.1) CC:=fun C =>
     reindex (bb C) (bb C) (Nf (r C))
    change g∈(qQ mp:Set _);rw[aW G mp]
    refine⟨z,K,by simp[z,norm_prod,fj],fun C => ?_,?_⟩
    · have c1:decide (C.1∈mp.3)=false:=dF2 (nE2 _)
      rw[c1];simp only[zS,bF2,↓reduceIte];set c7:=bb C
      refine⟨J2 ?_,by simpa[K] using (cj (r C)).2⟩
      ext a b
      simpa[K,sT,mP3,conjTranspose_apply, ←c7.symm.sum_comp,mA2] using cF (cF (J1 (cj (r C)).1)
       (c7.symm a)) (c7.symm b)
    · rw[cB];ext x y;simp only[zE,sA3,qM,z]
      have ek(B:P):M B (fun i=>x i.1) (fun i=>y i.1) =zf B*Nf B (fun i=>x i.1) (fun i=>y i.1):=by
       have:=cF (cF (ep B) (A B.1 fun i=>x i.1)) (A B.1 fun i=>y i.1)
       dsimp only[Matrix.smul_apply,smul_eq_mul,reindex_apply,submatrix_apply] at this
       rwa [sA,sA] at this
      simp_rw[ek,pM];congr 1;let gP:P→CC:=fun B=>Nf B (fun i=>x i.1) (fun i=>y i.1)
      have hsub_prod:(∏ B:P,gP B) =∏ B∈uV.image r,gP B :=
       (Finset.prod_subset (subset_univ _) fun B _ hni=>by
        refine ad B (nP2.mp fun hne => ?_) _ _
        obtain⟨C,rfl⟩:=aa B hne;exact hni (iG r (mU C))).symm
      rw[hsub_prod,Finset.prod_image fun _ _ _ _ h=>H h]
      refine pC rfl fun C _ => ?_
      dsimp only[gP,K,reindex_apply,submatrix_apply]
      exact congrArg₂ (Nf (r C)) (funext fun _=>rfl) (funext fun _=>rfl)
  · refine(cL3 _).mpr ?_
    rintro g ⟨z,K,hz,hK,cB⟩;obtain⟨B0q,cf,_⟩:=yB (by rw[J.2.2];exact mU (⟨0,hp⟩:Fin p))
    let B0:P:=⟨B0q,cf⟩;let ba (B:P) (C:mp.1) (e:r C=B):zB d C.1≃zB d B.1 :=
     (⟨fun u i=>u ⟨i.1,(e▸F C)▸i.2⟩,fun u i=>u ⟨i.1,(e▸F C).symm▸i.2⟩, fun _=>rfl,fun
      _=>rfl⟩:zB d C.1≃zB d (B.1∩zH d)).trans (A B.1).symm
    let M0 (B:P):MX (zB d B.1) (zB d B.1) CC :=
     if h:∃ C,r C=B then reindex (ba B _ h.choose_spec) (ba B _ h.choose_spec) (K h.choose) else 1
    let M (B:P):MX (zB d B.1) (zB d B.1) CC:=if B=B0 then z•M0 B else M0 B
    have c0 B:M0 B∈UG (zB d B.1) CC:=by
     by_cases h:∃ C,r C=B
     · simp only[M0,dP h];set q:=ba B _ h.choose_spec;have dm:=hK h.choose
       rw[dF2 (by simp[mp,a7]:h.choose.1∉mp.3)] at dm;exact J2 (xE fun a b=>by
        simpa[mP3,←q.sum_comp,mA2,q.symm.apply_eq_iff_eq] using cF (cF (J1 dm.1) (q.symm a)) (q.symm
         b))
     · dsimp only[M0];rw[dN h];exact(UG (zB d B.1) CC).one_mem
    refine sC4 ⟨M,fun B => ?_,?_⟩
    · by_cases h:B=B0
      · simp only[M,iP h];exact aU hz (c0 B)
      · simp only[M,iN h];exact c0 B
    · rw[cB];ext x y;simp only[zE,sA3,qM];rw[←mQ univ (fun B:P=>M B _ _) (mU B0)]
      have eg:M B0 (fun i=>x i.1) (fun i=>y i.1) =z*M0 B0 (fun i=>x i.1) (fun i=>y i.1):=by simp[M]
      have er:(∏ B∈uV.erase B0,M B (fun i=>x i.1) (fun i=>y i.1)) =∏ B∈uV.erase B0,M0 B (fun i=>x
       i.1) (fun i=>y i.1) :=
       pC rfl fun B hB=>by simp[M,nM hB]
      rw[eg,er,aX,mQ univ (fun B:P=>M0 B (fun i=>x i.1) (fun i=>y i.1)) (mU B0)]
      congr 1
      have hsub_prod:(∏ B:P,M0 B (fun i=>x i.1) (fun i=>y i.1)) =∏ B∈uV.image r,M0 B (fun i=>x i.1)
       (fun i=>y i.1) :=
       (Finset.prod_subset (subset_univ _) fun B _ hni=>by
        have c2 : ¬∃ C:mp.1,r C=B:=(fun⟨C,hC⟩ =>hni (hC▸iG r (mU C)));simp only[M0,dN c2]
        have he:B.1∩zH d=∅ :=nP2.mp fun hne=>c2 (aa B hne)
        have fb:(fun i:B.1=>x i.1)=fun i:B.1=>y i.1:=funext fun i=>by
         have d1:i.1∉zH d:=fun h =>nE2 i.1 (he▸K2 ⟨i.2,h⟩)
         exact fX (by have:=(x i.1).2;have:=(y i.1).2;have:=cm d1;omega)
        rw[fb];exact oE _).symm
      rw[hsub_prod,Finset.prod_image fun _ _ _ _ h=>H h]
      refine pC rfl fun C _ => ?_
      have O:∃ C':mp.1,r C'=r C:=⟨C,rfl⟩;have eb:cH O=C:=H (cQ O);simp only[M0,dP O,rA,bA2]
      have bt:∀(C':mp.1) (W:C'=C) (Z:r C'=r C),K C' (fun i:C'.1=>x i.1) (fun i:C'.1=>y i.1) =
        K C (fun i:C.1=>x i.1) (fun i:C.1=>y i.1):=by
       rintro _ rfl _;rfl
      exact(bt (cH O) eb (cQ O)).symm
 refine⟨d0,fun l E => ?_⟩
 have aA:∀(c:eV P),(∀ B:P,zC d (c B).1=zC d B.1) →∀ C:mp.1,((c (r
  C)).1∩zH d).Nonempty:=fun c hπ C =>
  (bD G _).mp ((hπ (r C)).symm▸(bD G _).mpr ((F C).symm▸mp.2.1 C.1 C.2))
 let Y:∀(c:eV P),(∀ B:P,zC d (c B).1=zC d B.1) →
  mp.1→mp.1:=fun c hπ C =>
  ⟨(c (r C)).1∩zH d,F2 ⟨I2 ⟨(c (r C)).1,(c (r C)).2,rfl⟩,aA c hπ C⟩⟩
 have X:∀(c:eV P) hπ (C:mp.1),r (Y c hπ C)=c (r C):=fun c hπ C =>
  ((cQ (ab (Y c hπ C))).2 (c (r C)) rfl).symm
 have ac(B:P):zC d (l⁻¹ B).1=zC d B.1:=(E (l⁻¹ B)).symm.trans (by simp)
 let τp:eV mp.1 :=
  {
   toFun:=Y l E
   invFun:=Y l⁻¹ ac
   left_inv:=fun C=>H (by simp[X])
   right_inv:=fun C=>H (by simp[X])}
 have hτ_mem:τp∈BA mp:=fun C =>
  ⟨(br G _).trans ((E (r C)).trans (F C▸(br G (r C).1).symm)),by simp[mp,a7]⟩
 refine⟨⟨τp,hτ_mem⟩,fun B1 B2 hσ => ?_,?_⟩
 · by_cases b1:B1=B2
   · left;subst b1;refine eX fun C=>H ?_
     simp[τp,X,hσ]
   · by_cases c5:(B1.1∩zH d).Nonempty
     · have eA:(B2.1∩zH d).Nonempty:=by
        have be:zC d B2.1=zC d B1.1:=by simpa[hσ] using E B1
        exact(bD G _).mp (be▸(bD G _).mpr c5)
       obtain⟨C1q,rfl⟩:=aa B1 c5;obtain⟨C2q,rfl⟩:=aa B2 eA
       right;refine⟨C1q,C2q,fun h=>b1 (kA r h),eX fun C=>H ?_⟩
       rw[show τp C=Y l E C from rfl,X l E C,hσ];by_cases W:C=C1q
       · subst W;simp
       · by_cases Z:C=C2q
         · subst Z;simp
         · rw[wN W Z,wN (H.ne W) (H.ne Z)]
     · left;refine eX fun C=>H ?_
       rw[show τp C=Y l E C from rfl,X l E C,hσ]
       have f5:r C≠B1:=fun h=>c5 (h▸(F C).symm▸mp.2.1 C.1 C.2)
       have f6:r C≠B2:=fun h=>c5 (by
        have be:zC d B1.1=zC d B2.1:=by simpa[hσ] using E B2
        exact(bD G _).mp (be▸(bD G _).mpr (h▸(F C).symm▸mp.2.1 C.1 C.2)))
       exact wN f5 f6
 · have f8:=cx mp;have f7:qH (1:eV (zA d))=1:=uX permMat_one
   simp only[qL,f8,f7,oX];suffices hpeq:qF J l E =
    qF mp.2 τp (fun C=>(hτ_mem C).1) by rw[hpeq]
   ext x i;by_cases hi:i∈zH d
   · obtain⟨C,ef,c6⟩:=yB (mp.2.2.2▸hi);let Cs:mp.1:=⟨C,ef⟩
     have f0:i∈(r Cs).1:=(K1 (show i∈(r Cs).1∩zH d from (F Cs).symm▸c6)).1
     have hL:=cF (pR2 J l E x (r Cs)) ⟨i,f0⟩
     have hR:=cF (pR2 mp.2 τp (fun D=>(hτ_mem D).1) x Cs) ⟨i,c6⟩
     change(qE J l E x i).1 =(qE mp.2 τp (fun D=>(hτ_mem D).1) x i).1
     rw[hL,hR];have aB:r (τp⁻¹ Cs)=l⁻¹ (r Cs):=X l⁻¹ ac Cs
     have f9:=ft G ((E (l⁻¹ (r Cs))).symm.trans (kA (fun D:P=>zC d D.1) (aS l (r Cs))))
      x ⟨i,(F Cs).symm▸c6⟩
     rw[f9];have bt:∀(C1q C2q:FS (Fin p)) (e1:(l⁻¹ (r Cs)).1∩zH d=C1q)
      (e2:(r Cs).1∩zH d=C2q) (h12:zC d C1q=zC d C2q)
      (h12':zC d ((l⁻¹ (r Cs)).1∩zH d) = zC d ((r Cs).1∩zH d))
      (hi1:i∈(r Cs).1∩zH d) (hi2:i∈C2q),
      (zZ d _ _ h12' (fun j=>x j.1) ⟨i,hi1⟩).1 =
       (zZ d C1q C2q h12 (fun j=>x j.1) ⟨i,hi2⟩).1:=by
      rintro _ _ rfl rfl _ _ _ _;rfl
     exact bt (τp⁻¹ Cs).1 Cs.1 (aB▸F (τp⁻¹ Cs)) (F Cs) _ _ _ c6
   · have W:=cm hi;have a1:=(qE J l E x i).2
     have a2:=(qE mp.2 τp (fun C=>(hτ_mem C).1) x i).2
     omega
private lemma cz {p} {d : Fin p → ℕ} (hp : 1 ≤ p)
 (J : ∀ i, 1 ≤ d i) (mp : zN d) (M : mp.3 = ∅) :
 let P:=a0 mp
 ∃(v:zL uV P) (N:BA mp→{e:eV P // ∀ B:P,zC d (e B).1=zC d
  B.1}),qT d P=qQ mp ∧(∀ c:qC mp,qL mp
  c=qH (qF v (N c.perm).1 (N c.perm).2)) ∧(∀(C1q C2q:mp.1) (w:zC d
  C1q.1=zC d C2q.1),∃(B1 B2:P) (W:zC d B1.1=zC d B2.1),
    qH (qF mp.2 (swap C1q C2q) (fun D=>by
     by_cases r:D=C1q;· subst r;rw[wL];exact w.symm
     by_cases o:D=C2q;· subst o;rw[wR];exact w
     rw[wN r o])) =
    qH (qF v (swap B1 B2) (fun B=>by
     by_cases r:B=B1;· subst r;rw[wL];exact W.symm
     by_cases o:B=B2;· subst o;rw[wR];exact W
     rw[wN r o]))):=by
 intro P;obtain⟨v,Y⟩:=fu mp M;have A:∀ C:mp.1,C.1∈P:=fun C=>uL2 _ C.2
 have aa:∀{B:FS (Fin p)},B∈P→B∉mp.1→zC d B=1 :=fun{B} hBP hn=>by
   rcases mW.mp hBP with h|h
   · exact fE (hn h)
   · obtain⟨i,H,rfl⟩:=I1 h;have ab:i∉zH d:=(yD2 H).2
     have:=J i
     have : ¬(2≤d i):=(fun o=>ab (F2 ⟨mU i,o⟩));simp only[zC,prod_singleton];omega
 let u:eV mp.1→eV P:=fun l =>
  {
   toFun:=fun B=>if h:B.1∈mp.1 then ⟨(l ⟨B.1,h⟩).1,A _⟩ else B
   invFun:=fun B=>if h:B.1∈mp.1 then ⟨(l⁻¹ ⟨B.1,h⟩).1,A _⟩ else B
   left_inv:=fun B=>by
    by_cases h:B.1∈mp.1
    · simp[h]
    · simp[h]
   right_inv:=fun B=>by
    by_cases h:B.1∈mp.1
    · simp[h]
    · simp[h]}
 have z:∀(l:eV mp.1),(∀ C:mp.1,zC d (l C).1=zC d C.1) →
  ∀ B:P,zC d (u l B).1=zC d B.1:=fun l hτ B=>by
  by_cases h:B.1∈mp.1
  · simpa[u,h] using hτ ⟨B.1,h⟩
  · simp[u,h]
 have K:∀(l:eV mp.1) (hτ:∀ C:mp.1,zC d (l C).1=zC d C.1),qF v (u l)
  (z l hτ) = qF mp.2 l hτ:=fun l hτ=>by
  refine eX fun x=>funext fun i => ?_
  change qE v (u l) (z l hτ) x i =qE mp.2 l hτ x i
  by_cases H:i∈zH d
  · obtain⟨C,O,G⟩:=yB (mp.2.2.2▸H);let Cs:mp.1:=⟨C,O⟩;let Bs:P:=⟨C,A Cs⟩
    have r:=cF (pR2 v (u l) (z l hτ) x Bs) ⟨i,G⟩;have o:=cF (pR2 mp.2 l hτ x Cs) ⟨i,G⟩
    change qE v (u l) (z l hτ) x i =qE mp.2 l hτ x i
    dsimp only at r o;rw[r,o]
    have X:∀(D:FS (Fin p)) (_:D=(l⁻¹ Cs).1) (hd1:zC d D=zC d C)
     (hd2:zC d (l⁻¹ Cs).1=zC d C),
     zZ d D C hd1 (fun j:D=>x j.1) ⟨i,G⟩ =
      zZ d (l⁻¹ Cs).1 C hd2 (fun j=>x j.1) ⟨i,G⟩:=by
     rintro _ rfl _ _;rfl
    exact X _ (by simp[u,Bs,Cs,O]) _ _
  · have Z:d i=1:=by
     have:=J i
     have : ¬(2≤d i):=(fun o=>H (F2 ⟨mU i,o⟩));omega
    exact fX (by
     have U:(qE v (u l) (z l hτ) x i).1<d i:=Fin.is_lt _
     have V:(qE mp.2 l hτ x i).1<d i:=Fin.is_lt _
     dsimp only[qE] at U V;simp only[Z] at U V;omega)
 refine⟨v,fun l=>⟨u l.1,z l.1 fun C=>(l.2 C).1⟩,?_,?_,?_⟩
 · have h:=(b7 hp J v).1;rwa [Y] at h
 · intro c;have an:c.refl=0:=(funext fun B =>fE (nE2 B.1 (M▸(F1 B.2).1)));have ad:=cx mp
   have ac:qH (1:eV (zA d))=1:=uX (xE fun x y=>by
    dsimp[qH];by_cases h:x=y<;>simp[h,mA2])
   rw[qL,an,ad,ac,oX];exact kA qH (K c.perm.1 _).symm
 · intro C1q C2q w;let B1:P:=⟨C1q.1,A C1q⟩;let B2:P:=⟨C2q.1,A C2q⟩;refine⟨B1,B2,w,?_⟩
   have aA:u (swap C1q C2q)=swap B1 B2:=eX fun B=>by
    change(if h:B.1∈mp.1 then (⟨(swap C1q C2q ⟨B.1,h⟩).1,_⟩:P) else B)=_
    by_cases h:B.1∈mp.1
    · rw[dP h];by_cases r:(⟨B.1,h⟩:mp.1)=C1q
      · have E:B=B1:=sX (show B.1=C1q.1 from kA Subtype.val r);rw[r,E,wL,wL]
      · by_cases o:(⟨B.1,h⟩:mp.1)=C2q
        · have F:B=B2:=sX (show B.1=C2q.1 from kA Subtype.val o);rw[o,F,wR,wR]
        · have E:B≠B1:=fun q=>r (sX (show B.1=C1q.1 from kA Subtype.val q))
          have F:B≠B2:=(fun q=>o (sX (show B.1=C2q.1 from kA Subtype.val q)));rw[wN r o,wN E F]
    · have E:B≠B1:=(fun q=>h (q▸C1q.2));have F:B≠B2:=(fun q=>h (q▸C2q.2));rw[dN h,wN E F]
   rw[←K];refine kA qH (eX fun x=>funext fun i => ?_)
   have:∀(a:eV P) (_:u (swap C1q C2q)=a)
    (hd1:∀ B:P,zC d (u (swap C1q C2q) B).1=zC d B.1)
    (hd2:∀ B:P,zC d (a B).1=zC d B.1),
    qE v (u (swap C1q C2q)) hd1 x i=qE v a hd2 x i:=by
    rintro _ rfl _ _;rfl
   exact this _ aA (z _ fun C=>by
    by_cases r:C=C1q;· subst r;simp[w.symm]
    by_cases o:C=C2q;· subst o;simp[w]
    simp[wN r o])
    (fun B=>by
     by_cases r:B=B1;· subst r;simp[B1,B2,w.symm]
     by_cases o:B=B2;· subst o;simp[B1,B2,w]
     simp[wN r o])
private lemma bE {p} {d : Fin p → ℕ} :
 (∃ mp:zN d,mp.3.Nonempty)↔3≤#(zJ d):=by
 constructor
 · rintro⟨mp,B,c⟩;obtain⟨l,e⟩:=mp.5 B c;exact le_trans l (cK2 fun i a =>
    F2 ⟨mU i,e i a⟩)
 · intro l;have u:zJ d⊆zH d:=fun i a =>F2 ⟨mU i,by have:=(F1 a).2;omega⟩
   let o:=(zH d\zJ d).image fun i=>({i} : FS (Fin p))
   let mp:zN d :=
    {
     blocks:=insert (zJ d) o
     bilBlocks:={zJ d}
     isPartition:=by
      refine⟨?_,?_,?_⟩
      · intro B c;rcases N1 c with rfl|c
        · exact yC2 (by omega)
        · obtain⟨i,_,rfl⟩:=I1 c;exact⟨i,mG i⟩
      · intro B1 h1 B2 h2 hne
        rcases N1 h1 with rfl|q <;> rcases N1 h2 with rfl|r
        · exact fE (hne rfl)
        · obtain⟨i,a,rfl⟩:=I1 r;exact dR2.mpr (yD2 a).2
        · obtain⟨i,a,rfl⟩:=I1 q;exact Finset.disjoint_singleton_left.mpr (yD2 a).2
        · obtain⟨i,_,rfl⟩:=I1 q;obtain⟨j,_,rfl⟩:=I1 r
          exact disjoint_singleton.mpr fun v=>hne (by rw[v])
      · ext i;simp only[o,mB,mN,mI,mem_sdiff];refine⟨?_,fun a => ?_⟩
        · rintro⟨_,rfl|⟨j,⟨w,_⟩,rfl⟩,h⟩
          · exact u h
          · exact(S1 h)▸w
        · by_cases e:i∈zJ d
          · exact⟨zJ d,oL rfl,e⟩
          · exact⟨{i},oR ⟨i,⟨a,e⟩,rfl⟩,mG i⟩
     bil_subset:=sU3 (mH _ _)
     bil_valid:=fun B c=>by rw[S1 c];exact⟨l,fun i a=>(F1 a).2⟩}
   exact⟨mp,zJ d,mG _⟩
private lemma bO {p} {d : Fin p → ℕ} (u : 1 ≤ p) (o : ∀ i, 1 ≤ d i) (G : SG (MG (zA d) CC)) :
 iP2 d G ↔
  ∃ A:OD d,A.1.bilBlocks=∅∧G=qS A:=by
 obtain⟨M,_,_,_,_⟩:=compact_overgroup_classification u o;constructor
 · rintro⟨P,l,S,rfl⟩;obtain⟨q,v⟩:=b7 u o l;set mp:=a7 l
   let e : {a:eV P // ∀ B:P,zC d (a B).1=zC d B.1} →
    qC mp:=fun a=>⟨0,cH (v a.1 a.2)⟩
   have y a:qH (qF l a.1 a.2)=qL mp (e a):=(cQ (v a.1 a.2)).2
   let H:SG (qC mp):=Subgroup.closure (e '' S);refine⟨⟨mp,H⟩,rfl,?_⟩
   have E:((fun a : {a:eV P // _}=>qH (qF l a.1 a.2)) '' S) =
    qL mp '' (e '' S):=by
    ext g;simp only[Set.mem_image];constructor
    · rintro⟨a,hσ,rfl⟩;exact⟨e a,⟨a,hσ,rfl⟩,(y a).symm⟩
    · rintro⟨_,⟨a,hσ,rfl⟩,rfl⟩;exact⟨a,hσ,y a⟩
   obtain⟨J,F,_,_,_⟩:=bC o mp;let w:qC mp →* MG (zA d) CC :=
    {toFun:=qL mp,map_one':=J,map_mul':=F}
   have K:Subgroup.closure (qL mp '' (e '' S)) =
    Subgroup.closure (qL mp '' (H:Set _)):=by
    change Subgroup.closure (w '' (e '' S))=Subgroup.closure (w '' (H:Set _))
    rw[←mH2,←mH2,closure_eq]
   rw[q,E,K];rfl
 · rintro⟨⟨mp,H⟩,D,rfl⟩;obtain⟨l,z,q,C,_⟩:=cz u o mp D
   refine⟨a0 mp,l,(fun c:qC mp=>z c.perm) '' (H:Set _),?_⟩
   dsimp only[qS];rw[q];congr 2;ext g;simp only[Set.mem_image];constructor
   · rintro⟨c,r,rfl⟩;exact⟨z c.perm,⟨c,r,rfl⟩,(C c).symm⟩
   · rintro⟨_,⟨c,r,rfl⟩,rfl⟩;exact⟨c,r,C c⟩
/-- Criterion for all overgroups partition-perm. -/
theorem every_overgroup_partitionPerm_iff {p : ℕ} {d : Fin p → ℕ} (hp : 1 ≤ p)
    (hd : ∀ i, 1 ≤ d i) :
    ((∀ G, IsCompactOvergroup d G → IsPartitionPermOvergroup d G) ↔
      (qubitFactors d).card ≤ 2) ∧
    ((∀ G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ),
        IsCompactOvergroup d G →
        IsConnected (G : Set (GeneralLinearGroup (TensorIdx d) ℂ)) →
        ∃ P, IsSetPartition Finset.univ P ∧ G = partitionUnitaryGroup d P) ↔
      (qubitFactors d).card ≤ 2) ∧
    (∀ (G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ))
      (P : Finset (Finset (Fin p))) (hP : IsSetPartition Finset.univ P)
      (T : Set (GeneralLinearGroup (TensorIdx d) ℂ)),
      (∀ g ∈ T, ∃ (σ : Equiv.Perm P) (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1)
        (u : GeneralLinearGroup (TensorIdx d) ℂ),
        u ∈ partitionUnitaryGroup d P ∧ g = permToGL (partPermEquiv hP σ hdim) * u) →
      G = partitionUnitaryGroup d P ⊔ Subgroup.closure T →
      IsPartitionPermOvergroup d G) := by
 obtain⟨A,E,C,_,_⟩:=compact_overgroup_classification hp hd
 obtain⟨c,y,_⟩:=connected_overgroup_classification hp hd
 have J:(∀ G,zG d G->iP2 d G) ↔#(zJ d)<=2:=by
  constructor
  · intro q;by_contra F;obtain⟨mp,a⟩:=(bE (d:=d)).mpr (by omega)
    obtain⟨e,r,h⟩:=(bO hp hd _).mp (q (qS ⟨mp,⊥⟩) (A ⟨mp,⊥⟩).1)
    have v:mp=e.1:=kA Sigma.fst (E h);rw[v] at a;exact Finset.not_nonempty_empty (r▸a)
  · intro H G w;obtain⟨e,rfl,_⟩:=C G w;refine(bO hp hd _).mpr ⟨e,?_,rfl⟩
    by_contra a;have h3:=bE.mp ⟨e.1,nonempty_iff_ne_empty.mpr a⟩;omega
 have K:(∀ G:SG (MG (zA d) CC),zG d G -> IC (G:Set (MG (zA d) CC)) ->∃
  P,zL uV P/\G=qT d P) ↔
  #(zJ d)<=2:=by
  constructor
  · intro q;by_contra F;obtain⟨mp,a⟩:=(bE (d:=d)).mpr (by omega)
    obtain⟨P,hP,h⟩:=q (qQ mp) (c mp).1 (c mp).2.2.1;rw[(b7 hp hd hP).1] at h
    have v:mp=a7 hP :=(y _ (c mp).1 (c mp).2.2.1).unique rfl h
    rw[v] at a;exact Finset.not_nonempty_empty a
  · intro H G w z;obtain⟨mp,rfl,_⟩:=y G w z
    have r:mp.3=∅:=bK fun a=>by have:=bE.mp ⟨mp,nonempty_iff_ne_empty.mpr a⟩;omega
    obtain⟨hP,_,D,_,_⟩:=cz hp hd mp r;exact⟨a0 mp,hP,D.symm⟩
 refine⟨J,K,fun G P hP T hT hG => ?_⟩
 let S:Set {σ:eV P // ∀ B:P,zC d (σ B).1=zC d B.1} :=
  {σ | ∃ g∈T,∃ u∈qT d P,g=qH (qF hP σ.1 σ.2)*u}
 refine⟨P,hP,S,hG.trans (lT (sup_le lS ((cL3 _).mpr ?_)) (sup_le lS ((cL3 _).mpr ?_)))⟩
 · intro g l;obtain⟨σ,hdim,u,o,rfl⟩:=hT g l
   exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (sC4 ⟨⟨σ,hdim⟩,⟨_,l,u,o,rfl⟩,rfl⟩))
    (Subgroup.mem_sup_left o)
 · rintro _ ⟨σ,⟨g,l,u,o,rfl⟩,rfl⟩;change qH (qF hP σ.1 σ.2)∈_
   have:qH (qF hP σ.1 σ.2)=qH (qF hP σ.1 σ.2)*u*u⁻¹ :=by group
   rw[this];exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (sC4 l))
    (Subgroup.mem_sup_left (Subgroup.inv_mem _ o))
/-- Criterion for all overgroups swap-generated. -/
theorem every_overgroup_swapGenerated_iff {p : ℕ} {d : Fin p → ℕ} (hp : 1 ≤ p)
    (hd : ∀ i, 1 ≤ d i) :
    (∀ G, IsCompactOvergroup d G → IsSwapGeneratedOvergroup d G) ↔
      (qubitFactors d).card ≤ 2 ∧
        ∀ P, IsSetPartition (activeFactors d) P → IsSwapExhaustiveDimProfile d P := by
 obtain⟨dm,ea,e0,_,_⟩:=compact_overgroup_classification hp hd
 have ac:∀{G},iW d G ->∃(mp:zN d) (T:Set (BA mp)),mp.3=∅ /\(∀ l∈T,∃ C1q
  C2q:mp.1,C1q≠C2q/\l.1=swap C1q C2q) /\
   G=qS ⟨mp,Subgroup.closure ((fun l=>⟨0,l⟩) '' T)⟩:=by
  rintro G ⟨P,y,S,rfl⟩;obtain⟨c2,aA⟩:=b7 hp hd y;set mp:=a7 y
  have N(o : {q:P×P // zC d q.1.1=zC d q.2.1}) (B:P):zC d (swap o.1.1 o.1.2
   B).1=zC d B.1:=by
   by_cases r:B=o.1.1;· subst r;simp[o.2]
   by_cases h2:B=o.1.2;· subst h2;simp[o.2]
   rw[wN r h2]
  let fτ : {q:P×P // zC d q.1.1=zC d q.2.1}->BA mp :=
   fun o=>cH (aA (swap o.1.1 o.1.2) (N o))
  let T:Set (BA mp):={l | l∈fτ '' S/\l≠1};refine⟨mp,T,rfl,?_,?_⟩
  · rintro l ⟨⟨o,_,rfl⟩,ek⟩;rcases(cQ (aA _ (N o))).1 o.1.1 o.1.2 rfl with r|h2
    · exact fE (ek (sX r))
    · exact h2
  · obtain⟨cf,ef,_,_,_⟩:=bC hd mp;let c0:qC mp →* MG (zA d) CC :=
     {toFun:=qL mp,map_one':=cf,map_mul':=ef}
    dsimp only[qS];rw[c2];congr 1
    have fb:Subgroup.closure (c0 '' (Subgroup.closure ((fun l:BA mp=>(⟨0,l⟩:qC mp)) ''
     T) :Set (qC mp))) =Subgroup.closure (c0 '' ((fun l:BA mp=>(⟨0,l⟩:qC
     mp)) '' T)) :=by rw[<-mH2,<-mH2,closure_eq]
    rw[show qL mp=c0 from rfl,fb]
    apply lT<;>refine(cL3 _).mpr ?_
    · rintro _ ⟨o,ep,rfl⟩;have V:=(cQ (aA _ (N o))).2;dsimp only;rw[V];by_cases r:fτ o=1
      · have d3:(⟨0,fτ o⟩:qC mp)=1:=by rw[r];rfl
        change qL mp ⟨0,fτ o⟩∈_;rw[d3,cf];exact Subgroup.one_mem _
      · exact sC4 ⟨⟨0,fτ o⟩,⟨fτ o,⟨⟨o,ep,rfl⟩,r⟩,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨_,⟨⟨o,ep,rfl⟩,_⟩,rfl⟩,rfl⟩
      have V:qH (qF y (swap o.1.1 o.1.2) (N o)) =qL mp ⟨0,fτ o⟩:=(cQ (aA
       _ (N o))).2
      change qL mp ⟨0,fτ o⟩∈_;rw[<-V];exact sC4 ⟨o,ep,rfl⟩
 constructor
 · intro ba
   have eB : #(zJ d)<=2 :=(every_overgroup_partitionPerm_iff hp hd).1.mp fun G hov=>by
     obtain⟨mp,T,U,_,rfl⟩:=ac (ba G hov);exact(bO hp hd _).mpr ⟨⟨mp,_⟩,U,rfl⟩
   refine⟨eB,fun P y => ?_⟩
   let mp:zN d :=
    {
     blocks:=P,bilBlocks:=∅,isPartition:=y,
     bil_subset:=qB _,
     bil_valid:=fun _ h=>fE (nE2 _ h)}
   have an:∀(H:SG (qC mp)),
    (∀ c∈H,∀ C1q C2q:mp.1,C1q≠C2q -> c.perm.1≠swap C1q C2q)->H=⊥:=by
    intro H hns;obtain⟨fW,T,_,hT,V⟩:=ac (ba (qS ⟨mp,H⟩) (dm ⟨mp,H⟩).1)
    have cj:=ea V;have fL:mp=fW:=kA Sigma.fst cj;subst fL
    have c5:H=Subgroup.closure ((fun l=>⟨0,l⟩) '' T):=eq_of_heq (Sigma.ext_iff.mp cj).2
    have f8:T=∅:=Set.eq_empty_iff_forall_notMem.mpr fun l hτ=>by
     obtain⟨C1q,C2q,W,J⟩:=hT l hτ;have c3:(⟨0,l⟩:qC mp)∈H :=c5▸sC4 ⟨l,hτ,rfl⟩
     exact hns _ c3 C1q C2q W J
    simp[c5,f8]
   let ab:BA mp →* qC mp :=
    {
     toFun:=fun l=>⟨0,l⟩
     map_one':=rfl
     map_mul':=fun _ _=>cX (funext fun B =>
      fE (nE2 B.1 (F1 B.2).1)) rfl}
   have ad:∀(a:eV mp.1),a∈BA mp -> sign a=1 -> a≠1->False:=fun a hπ hs W=>by
    let A:qC mp:=ab ⟨a,hπ⟩;have d2:=an (zpowers A) fun c E D1q D2q hD J=>by
     obtain⟨k,rfl⟩:=Subgroup.mem_zpowers_iff.mp E;have r:(A^k).perm.1=a^k:=by
      have hk:(A^k).perm=⟨a,hπ⟩^k:=by
       rw[show A^k=ab (⟨a,hπ⟩^k) from (map_zpow ab ⟨a,hπ⟩ k).symm];rfl
      rw[hk];exact Subgroup.coe_zpow (BA mp) ⟨a,hπ⟩ k
     have eC:=kA sign (r.symm.trans J);rw[map_zpow,hs,one_zpow,sign_swap hD] at eC
     exact xJ (kA Units.val eC) (by norm_num)
    have fj:A=1:=gB.mp (d2▸mZ3 A);have hp:=kA (fun c:qC mp=>c.perm.1) fj
    exact W ((show a=A.perm.1 from rfl).trans hp)
   have aa:∀{X Y:mp.1},zC d X.1=zC d Y.1 -> swap X Y∈BA mp:=fun{X Y} hXY D =>
    ⟨by
     by_cases u:D=X;· subst u;simp[hXY]
     by_cases v:D=Y;· subst v;simp[hXY]
     rw[wN u v],by simp[mp]⟩
   refine⟨fun m => ?_,fun m1 m2 fr fz => ?_⟩
   · by_contra fZ
     obtain⟨s,hs,fT⟩:=eS2 (s:=P.filter fun B=>zC d B=m) (n:=3) (by omega)
     obtain⟨z,w,cm,f3,f4,f6,rfl⟩:=Finset.card_eq_three.mp fT
     have F:∀{b},b∈({z,w,cm} : FS _)->b∈P/\zC d b=m :=fun hb=>F1 (hs hb)
     let C1q:mp.1:=⟨z,(F (by simp)).1⟩;let C2q:mp.1:=⟨w,(F (by simp)).1⟩
     let C3:mp.1:=⟨cm,(F (by simp)).1⟩;have d0:C1q≠C2q:=fun e=>f3 (kA Subtype.val e)
     have eU:C1q≠C3:=(fun e=>f4 (kA Subtype.val e));have f0:C2q≠C3:=fun e=>f6 (kA Subtype.val e)
     exact ad (swap C1q C2q*swap C2q C3) ((BA mp).mul_mem (aa ((F (b:=z) (by
       simp)).2.trans (F (b:=w) (by
       simp)).2.symm)) (aa ((F (b:=w) (by simp)).2.trans (F (b:=cm) (by simp)).2.symm)))
      (by rw[map_mul,sign_swap d0,sign_swap f0];rfl)
      (fun e=>d0 (by simpa[wN d0 eU] using (eF e C1q).symm))
   · by_contra be
     obtain⟨s₁,fQ,d4⟩:=eS2 fr;obtain⟨s2,fR,f9⟩:=eS2 fz;obtain⟨Z,a2,ha,rfl⟩:=yT2 d4
     obtain⟨z,w,hb,rfl⟩:=yT2 f9;have K:∀{x},x∈({Z,a2} : FS _)->x∈P/\zC d x=m1:=fun h=>F1 (fQ
      h)
     have M:∀{x},x∈({z,w} : FS _)->x∈P/\zC d x=m2:=fun h=>F1 (fR h)
     let A1:mp.1:=⟨Z,(K (by simp)).1⟩;let A2:mp.1:=⟨a2,(K (by simp)).1⟩
     let B1:mp.1:=⟨z,(M (by simp)).1⟩;let B2:mp.1:=⟨w,(M (by simp)).1⟩
     have cA:A1≠A2:=(fun e=>ha (kA Subtype.val e));have cB:B1≠B2:=fun e=>hb (kA Subtype.val e)
     have n1:A1≠B1:=fun e=>be ((K (x:=Z) (by
      simp)).2.symm.trans ((kA (fun X:mp.1=>zC d X.1) e).trans (M (x:=z) (by simp)).2))
     have n2:A1≠B2:=fun e=>be ((K (x:=Z) (by
      simp)).2.symm.trans ((kA (fun X:mp.1=>zC d X.1) e).trans (M (x:=w) (by simp)).2))
     exact ad (swap A1 A2*swap B1 B2) ((BA mp).mul_mem (aa ((K (x:=Z) (by
       simp)).2.trans (K (x:=a2) (by
       simp)).2.symm)) (aa ((M (x:=z) (by simp)).2.trans (M (x:=w) (by simp)).2.symm)))
      (by rw[map_mul,sign_swap cA,sign_swap cB];rfl)
      (fun e=>cA (by simpa[wN n1 n2] using (eF e A1).symm))
 · rintro⟨eB,dw⟩ G hov;obtain⟨⟨mp,H⟩,rfl,_⟩:=e0 G hov
   have U:mp.3=∅:=bK fun W=>by have:=bE.mp ⟨mp,nonempty_iff_ne_empty.mpr W⟩;omega
   obtain⟨c7,c4⟩:=dw mp.1 mp.2;have aB:∀ l:BA mp,l.1=1 \/
    ∃ C1q C2q:mp.1,zC d C1q.1=zC d C2q.1/\l.1=swap C1q C2q:=by
    intro l;by_cases r:l.1=1
    · exact oL r
    · right
      obtain⟨C1q,d1⟩:∃ C:mp.1,l.1 C≠C:=by by_contra ba;exact r (eX fun C=>nN3 fun h=>ba ⟨C,h⟩)
      let C2q:=l.1 C1q;have O:zC d C1q.1=zC d C2q.1:=((l.2 C1q).1).symm
      set m:=zC d C1q.1
      have bt:({C1q.1,C2q.1} : FS _)⊆mp.1.filter (fun B=>zC d B=m):=by
       intro B hB;rcases N1 hB with rfl|hB
       · exact F2 ⟨C1q.2,rfl⟩
       · rw[S1 hB];exact F2 ⟨C2q.2,O.symm⟩
      have f7:2<=#(mp.1.filter fun B=>zC d B=m):=by
       have E:({C1q.1,C2q.1} : FS _).card=2 :=cR fun h=>d1 (sX h).symm
       exact E▸cK2 bt
      have c6:mp.1.filter (fun B=>zC d B=m)={C1q.1,C2q.1} :=(qS2 bt (by
        rw[cR fun h=>d1 (sX h).symm];exact c7 m)).symm
      refine⟨C1q,C2q,O,eX fun D => ?_⟩
      by_cases u:D=C1q;· subst u;simp[C2q]
      by_cases v:D=C2q
      · subst v;simp only[wR]
        have c3:(l.1 C2q).1∈({C1q.1,C2q.1} : FS _):=c6▸F2 ⟨(l.1 C2q).2,(l.2 C2q).1.trans O.symm⟩
        rcases N1 c3 with h|h
        · exact sX h
        · exact fE (d1 (l.1.injective (sX (S1 h))))
      · rw[wN u v];by_contra hD;have f5:2<=#(mp.1.filter fun B=>zC d B=zC d
         D.1):=by
         have eg:D.1≠(l.1 D).1:=fun h=>hD (sX h).symm
         exact(cR eg)▸cK2 fun B hB=>by
          simp only[mN,mS] at hB;rcases hB with rfl|rfl
          · exact F2 ⟨D.2,rfl⟩
          · exact F2 ⟨(l.1 D).2,(l.2 D).1⟩
        have eb:zC d D.1=m:=c4 _ _ f5 f7;have eA:D.1∈({C1q.1,C2q.1} : FS _) :=c6▸F2 ⟨D.2,eb⟩
        simp only[mN,mS] at eA;rcases eA with h|h
        · exact u (sX h)
        · exact v (sX h)
   obtain⟨y,_,c2,fY,b0⟩:=cz hp hd mp U;let S:Set {q:(a0 mp)×(a0 mp) //
    zC d q.1.1=zC d q.2.1} :=
    {q | ∃ c∈H,qL mp c = qH (qF y (swap q.1.1 q.1.2) fun B=>by
      by_cases u:B=q.1.1;· subst u;simp[q.2]
      by_cases v:B=q.1.2;· subst v;simp[q.2]
      rw[wN u v])}
   refine⟨a0 mp,y,S,?_⟩
   dsimp only[qS];rw[c2];congr 1
   apply lT<;>refine(cL3 _).mpr ?_
   · rintro _ ⟨c,E,rfl⟩;rcases aB c.perm with r|⟨C1q,C2q,O,J⟩
     · have ev:c.refl=0:=funext fun B =>
        fE (nE2 B.1 (U▸(F1 B.2).1))
       have d3:c=1:=cX ev (sX r);rw[d3,(bC hd mp).1];exact Subgroup.one_mem _
     · obtain⟨B1,B2,c1,er⟩:=b0 C1q C2q O
       have ev:c.refl=0:=(funext fun B =>fE (nE2 B.1 (U▸(F1 B.2).1)));have fO:=cx mp
       have bb:qL mp c =qH (qF y (swap B1 B2) fun B=>by
         by_cases u:B=B1;· subst u;simp[c1]
         by_cases v:B=B2;· subst v;simp[c1]
         rw[wN u v]):=by
        rw[<-er,qL,ev,fO,(@cv p d).2.1,oX]
        refine kA qH (eX fun x=>funext fun i => ?_)
        have:∀(a:eV mp.1) (_:c.perm.1=a)
         (e1:∀ D:mp.1,zC d (c.perm.1 D).1=zC d D.1)
         (e2:∀ D:mp.1,zC d (a D).1=zC d D.1),
         qE mp.2 c.perm.1 e1 x i =
          qE mp.2 a e2 x i:=by rintro _ rfl _ _;rfl
        exact this _ J (fun D=>(c.perm.2 D).1) (fun D=>by rw[<-J];exact(c.perm.2 D).1)
       rw[bb];exact sC4 ⟨⟨(B1,B2),c1⟩,⟨c,E,bb⟩,rfl⟩
   · rintro _ ⟨q,⟨c,E,bb⟩,rfl⟩;dsimp only;rw[<-bb];exact sC4 ⟨c,E,rfl⟩
private def aE {p : ℕ} (Q S : FS (Fin p)) : FS (FS (FS (Fin p))×FS (FS (Fin p))) :=
 ((Q∪S).powerset.powerset ×ˢ (Q∪S).powerset.powerset).filter fun a => zL (Q∪S)
 a.1∧a.2⊆a.1∧∀ B∈a.2,3≤#B∧B⊆Q
private lemma ee {p : ℕ} {U V : FS (Fin p)} {a : FS (FS (Fin p)) × FS (FS (Fin p))}
 (h : zL (U ∪ V) a.1) (e : a.2 ⊆ a.1)
 (i : ∀ D ∈ a.2, 3 ≤ #D ∧ D ⊆ U) :a∈aE U V:=by
 have c:a.1⊆(U∪V).powerset:=fun D hD=>wP fun y l =>h.2.2▸(show y∈a.1.biUnion id from wB ⟨D,hD,l⟩)
 exact F2 ⟨mem_product.mpr ⟨wP c,wP (e.trans c)⟩,h,e,i⟩
private def bF {p : ℕ} (c : Fin p) (A C : FS (Fin p)) (b : Bool)
 (a : FS (FS (Fin p)) × FS (FS (Fin p))) :
 FS (FS (Fin p))×FS (FS (Fin p)) :=
 (insert (insert c (A∪C)) a.1,if b then insert (insert c (A∪C)) a.2 else a.2)
private lemma fv {p : ℕ} {Q S : FS (Fin p)} (Z : DJ Q S) {a : Fin p}
 {A1 C1q A2 C2q : FS (Fin p)} {l q : Bool}
 {e i : FS (FS (Fin p)) × FS (FS (Fin p))}
 (v : A1 ⊆ Q.erase a) (z : C1q ⊆ S.erase a)
 (w : A2 ⊆ Q.erase a) (E : C2q ⊆ S.erase a)
 (O : e ∈ aE (Q.erase a \ A1) (S.erase a \ C1q))
 (G : i ∈ aE (Q.erase a \ A2) (S.erase a \ C2q))
 (a1 : bF a A1 C1q l e = bF a A2 C2q q i) :
 A1=A2∧C1q=C2q∧l=q∧e=i:=by
 set Q':=Q.erase a;set S':=S.erase a
 have o:DJ Q' S':=Disjoint.mono (erase_subset _ _) (erase_subset _ _) Z;obtain⟨M,F⟩:=Prod.mk.inj a1
 have u:∀{A C pm},pm∈aE (Q'\A) (S'\C)→∀ D∈pm.1,a∉D :=fun{A C pm} hpm D hD h =>
   have hx:=(F1 hpm).2.1.2.2 ▸(show a∈pm.1.biUnion id from wB ⟨D,hD,h⟩)
   (mW.mp hx).elim (fun m=>nR3 a Q (yD2 m).1) (fun m=>nR3 a S (yD2 m).1)
 have hB:insert a (A1∪C1q)=insert a (A2∪C2q) :=(N1 (M▸mH _ _)).resolve_right fun h=>u G _ h (mH _ _)
 have N:∀{A C},A⊆Q'→C⊆S' → a∉A∪C:=fun H J h=>(mW.mp h).elim
  (fun h=>nR3 _ _ (H h)) (fun h=>nR3 _ _ (J h))
 have K:A1∪C1q=A2∪C2q:=by simpa[eI2 (N v z),eI2 (N w E)] using kA (·.erase a) hB
 have r:∀{U V A C:FS (Fin p)},DJ U V→A⊆U→C⊆V→(A∪C)∩U=A :=fun d0 H J=>fE2 fun y=>⟨fun h=>(mW.mp (K1
  h).1).elim id fun c=>(D1 d0 (K1 h).2 (J c)).elim,fun h=>K2 ⟨uL2 _ h,H h⟩⟩
 obtain rfl:A1=A2:=by rw[←r o v z,K,r o w E]
 obtain rfl:C1q=C2q:=by rw[←r o.symm z v,Finset.union_comm C1q,K,Finset.union_comm A1,r o.symm E w]
 have X:insert a (A1∪C1q)∉e.1:=fun h=>u O _ h (mH _ _)
 have Y:insert a (A1∪C1q)∉i.1:=fun h=>u G _ h (mH _ _)
 have P:insert a (A1∪C1q)∉e.2:=fun h=>X ((F1 O).2.2.1 h)
 have W:insert a (A1∪C1q)∉i.2:=fun h=>Y ((F1 G).2.2.1 h)
 obtain rfl:l=q:=by
  have hm:=kA (insert a (A1∪C1q) ∈ ·) F
  cases l<;>cases q<;>simp[P,W] at hm ⊢
 exact⟨rfl,rfl,rfl,pE2 (by simpa[eI2 X,eI2 Y] using kA (·.erase (insert a (A1∪C1q))) M) (by
   cases l;· exact F
   · simpa[eI2 P,eI2 W] using kA (·.erase (insert a (A1∪C1q))) F)⟩
private lemma fw {p : ℕ} {Q S : FS (Fin p)} (K : DJ Q S) {i : Fin p} (hx : i ∈ Q ∪ S) : aE Q
 S=((Q.erase i).powerset ×ˢ (S.erase i).powerset).biUnion fun u => (if i∈Q∧u.2=∅∧2≤#u.1 then
 ({false,true} : FS Bool) else {false}).biUnion
   fun b=>(aE (Q.erase i\u.1) (S.erase i\u.2)).image (bF i u.1 u.2 b):=by
 set Q':=Q.erase i;set S':=S.erase i
 have aa:DJ Q' S':=Disjoint.mono (erase_subset _ _) (erase_subset _ _) K
 have b2:∀{A C},i∉(Q'\A)∪(S'\C):=fun h=>(mW.mp h).elim (fun h=>nR3 i Q (yD2 h).1)
  (fun h=>nR3 i S (yD2 h).1)
 let N (A C:FS (Fin p)):FS Bool :=
  if i∈Q∧C=∅∧2≤#A then {false,true} else {false}
 refine sA2 (fun l F => ?_) (fun l F => ?_)
 · simp only[mB,mem_product,mP,mI];obtain⟨_,v,a2,U⟩:=F1 F;obtain⟨B0,O,ad⟩:=yB (by rwa [v.2.2])
   have W:i∈B0:=ad
   have z {D y} (hD:D∈l.1) (hy:y∈D):y∈Q∪S :=v.2.2▸(show y∈l.1.biUnion id from wB ⟨D,hD,hy⟩)
   have P:insert i (B0∩Q'∪B0∩S')=B0:=fE2 fun y=>by
    have a1:y∈B0→y∈Q∨y∈S:=(fun hy=>mW.mp (z O hy));simp only[mN,mW,mem_inter,Q',S',mem_erase]
    by_cases e:y=i;· simp[e,W]
    simp only[e,ne_eq,not_false_eq_true,tA2,false_or,←and_or_left];exact⟨And.left,fun h=>⟨h,a1 h⟩⟩
   have b0:decide (B0∈l.2)∈N (B0∩Q') (B0∩S'):=by
    by_cases r:i∈Q∧B0∩S'=∅∧2≤#(B0∩Q')
    · simp only[N,iP r];cases decide (B0∈l.2)<;>simp
    · simp only[N,iN r,mS,decide_eq_false_iff_not];intro aA;obtain⟨h3,X⟩:=U B0 aA
      have Y:B0∩S'=∅:=eM3 fun y hy =>D1 K (X (K1 hy).1) (oM (K1 hy).2)
      rw[←P,Y,Finset.union_empty,cN fun h =>
       nR3 _ _ (K1 h).2] at h3
      change 3≤#(B0∩Q')+1 at h3;exact r ⟨X ad,Y,by omega⟩
   have o:zL (Q'\(B0∩Q')∪S'\(B0∩S')) (l.1.erase B0) :=⟨fun D hD=>v.1 D (oM hD),fun _ h1q
    _ h2q=>v.2.1 (oM h1q) (oM h2q),fE2 fun y=>by
      have he:y∈Q'\(B0∩Q')∪S'\(B0∩S')↔y∈Q∪S∧y∉B0:=by
       simp only[mW,mem_sdiff,mem_inter,Q',S',mem_erase];by_cases e:y=i;· simp[e,W]
       simp only[e,ne_eq,not_false_eq_true,tA2]
       exact⟨fun h=>h.elim (fun q=>⟨oL q.1,fun b=>q.2 ⟨b,q.1⟩⟩) fun q=>⟨oR q.1,fun b=>q.2
        ⟨b,q.1⟩⟩,fun⟨h,b⟩=>h.elim (fun q=>oL ⟨q,fun c=>b c.1⟩) fun q=>oR ⟨q,fun c=>b c.1⟩⟩
      simp only[he,mB,mem_erase,id_eq]
      refine⟨fun⟨D,⟨aB,w⟩,hy⟩=>⟨z w hy,D1 (v.2.1 w O aB) hy⟩,fun⟨ba,J⟩ => ?_⟩
      obtain⟨D,w,hy⟩:=yB (by rwa [v.2.2]);exact⟨D,⟨fun e=>J (e▸hy),w⟩,hy⟩⟩
   have M:(l.1.erase B0,l.2.erase B0)∈aE (Q'\(B0∩Q')) (S'\(B0∩S')) :=ee o (Finset.erase_subset_erase
    B0 a2) fun D hD =>
     ⟨(U D (oM hD)).1,fun y hy =>
      (mW.mp (o.2.2▸(show y∈(l.1.erase B0).biUnion id from wB ⟨D,Finset.erase_subset_erase B0 a2
       hD,hy⟩))).resolve_right
       fun h=>D1 K ((U D (oM hD)).2 hy) (oM (yD2 h).1)⟩
   refine⟨(B0∩Q',B0∩S'),⟨inter_subset_right,inter_subset_right⟩,_,b0,(l.1.erase B0,l.2.erase
    B0),M,pE2 (by dsimp only[bF];rw[P,iE3 O]) ?_⟩
   dsimp only[bF];by_cases h:B0∈l.2
   · rw[dT3 h,iP rfl,P,iE3 h]
   · rw[dF2 h,iN Bool.false_ne_true,Finset.erase_eq_of_notMem h]
 · simp only[mB,mem_product,mP,mI] at F;rcases F with ⟨⟨A,C⟩,⟨H,hC⟩,b,hb,G,M,rfl⟩
   obtain⟨_,o,Z,V⟩:=F1 M;set B0:=insert i (A∪C)
   have ab:∀ D∈G.1,DJ B0 D:=fun D hD=>D2 fun y h1 h2=>by
    have hU:=o.2.2▸(show y∈G.1.biUnion id from wB ⟨D,hD,h2⟩);rcases N1 h1 with rfl|an;· exact b2 hU
    rcases mW.mp an with a|c<;>rcases mW.mp hU with h|h
    exacts[(yD2 h).2 a,D1 aa (H a) (yD2 h).1,D1 aa (yD2 h).1 (hC c),(yD2 h).2 c]
   have b1:B0∪(Q'\A∪S'\C)=Q∪S:=fE2 fun y=>⟨fun hy=>by
    rcases mW.mp hy with m|m
    · rcases N1 m with rfl|m;· exact hx
      exact(mW.mp m).elim (fun a=>uL2 _ (oM (H a))) (fun c=>uR2 _ (oM (hC c)))
    · exact(mW.mp m).elim (fun q=>uL2 _ (oM (yD2 q).1)) (fun s=>uR2 _ (oM (yD2 s).1)),
    fun hy=>by
     by_cases e:y=i;· exact uL2 _ (e▸mH _ _)
     rcases mW.mp hy with q|s
     · by_cases a:y∈A
       · exact uL2 _ (mJ2 (uL2 _ a))
       · exact uR2 _ (uL2 _ (wD2 ⟨wE ⟨e,q⟩,a⟩))
     · by_cases c:y∈C
       · exact uL2 _ (mJ2 (uR2 _ c))
       · exact uR2 _ (uR2 _ (wD2 ⟨wE ⟨e,s⟩,c⟩))⟩
   have z:(insert B0 G.1).biUnion id=Q∪S :=(Finset.biUnion_insert.trans (kA (B0 ∪ ·) o.2.2)).trans
    b1
   refine ee ⟨fun D hD=>(N1 hD).elim (fun e=>e▸⟨i,mH _ _⟩) (o.1 D),fun D1q h1q D2q h2q J=>by
     rcases N1 h1q with rfl|g1<;>rcases N1 h2q with rfl|g2
     exacts[(J rfl).elim,ab D2q g2,(ab D1q g1).symm,o.2.1 g1 g2 J],z⟩
    (by cases b;exacts[Z.trans (subset_insert _ _),Finset.insert_subset_insert _ Z])
    fun D hD => ?_
   have ho:∀ E∈G.2,3≤#E∧E⊆Q:=fun E hE =>
    ⟨(V E hE).1,(V E hE).2.trans (sdiff_subset.trans (erase_subset _ _))⟩
   cases b;· exact ho D hD
   rcases N1 hD with rfl|hD
   · have r:i∈Q∧C=∅∧2≤#A :=bK fun n=>(by simp[n] at hb:False)
     change 3≤(insert i (A∪C)).card∧insert i (A∪C)⊆Q
     rw[r.2.1,Finset.union_empty,cN fun h=>nR3 _ _ (H h)]
     exact⟨Nat.succ_le_succ r.2.2,Finset.insert_subset_iff.mpr ⟨r.1,H.trans (erase_subset _ _)⟩⟩
   · exact ho D hD
private lemma eh {p : ℕ} {Q S : FS (Fin p)} (v : DJ Q S) {a : Fin p} (K : a ∈ Q ∪ S) : #(aE Q S) = ∑
 A∈(Q.erase a).powerset,∑ C∈(S.erase a).powerset, (if a∈Q∧C=∅∧2≤#A then 2 else 1) *
    (aE ((Q.erase a)\A) ((S.erase a)\C)).card:=by
 set Q':=Q.erase a;set S':=S.erase a;let y (A C:FS (Fin p)):FS Bool :=
  if a∈Q∧C=∅∧2≤#A then {false,true} else {false}
 let w:=bF a;let i (ac:FS (Fin p)×FS (Fin p)):=(y ac.1 ac.2).biUnion fun b =>
  (aE (Q'\ac.1) (S'\ac.2)).image (w ac.1 ac.2 b)
 have q := @fv p Q S v a;have E:aE Q S=(Q'.powerset ×ˢ S'.powerset).biUnion i :=fw v K
 rw[E,Finset.card_biUnion fun a1 z a2 D u=>D2 fun _ m1 m2=>by
  obtain⟨F,_,M,c,rfl⟩:=by simpa only[i,mB,mI] using m1
  obtain⟨G,_,N,h,r⟩:=by simpa only[i,mB,mI] using m2
  obtain⟨H,J,_⟩:=q (yP2 (mem_product.mp z).1) (yP2 (mem_product.mp z).2) (yP2 (mem_product.mp D).1)
   (yP2 (mem_product.mp D).2) c h r.symm
  exact u (pE2 H J),Finset.sum_product]
 refine sC rfl fun A hA=>sC rfl fun C hC => ?_
 have l:=yP2 hA;have o:=yP2 hC
 dsimp only[i];rw[Finset.card_biUnion fun F _ G _ u=>D2 fun _ m1 m2=>by
  obtain⟨M,c,rfl⟩:=I1 m1;obtain⟨N,h,r⟩:=I1 m2;exact u (q l o l o c h r.symm).2.2.1]
 simp_rw[show ∀ b,((aE (Q'\A) (S'\C)).image (w A C b)).card=_ from fun b =>
  Finset.card_image_of_injOn fun _ c _ h e=>(q l o l o c h e).2.2.2,
  sK3,qM]
 congr 1;dsimp only[y];split_ifs<;>simp
private lemma cC {a : Type} (U : FS a) (f : ℕ → ℕ) : (∑ A∈U.powerset,f #A) =
  ∑ k∈Finset.range (#U+1),choose #U k*f k:=by
 classical
 have e:U.powerset=(Finset.range (#U+1)).biUnion (fun k=>U.powersetCard k):=by
  ext A;refine⟨fun h=>wB ⟨#A,mem_range.mpr (Nat.lt_succ_of_le (cK2 (yP2 h))),C2 ⟨yP2 h,rfl⟩⟩,
   fun h=>by
    obtain⟨_,_,c⟩:=yB h;exact wP (C1 c).1⟩
 rw[e,Finset.sum_biUnion fun k1 _ k2 _ i=>D2 fun A h1 h2 =>
  i ((C1 h1).2.symm.trans (C1 h2).2)]
 refine sC rfl fun k _ => ?_
 rw[sC rfl fun A c=>kA f (C1 c).2,sK3,card_powersetCard,qM]
private lemma bQ {p : ℕ} : ∀(q s:ℕ) (Q S:FS (Fin p)), #Q=q→#S=s→DJ Q S → #(aE Q
 S)=qZ q s
 | 0,0,Q,S,hQ,hS,_=>by
  rw[card_eq_zero.mp hQ,card_eq_zero.mp hS]
  have:aE (∅ : FS (Fin p)) ∅={(∅,∅)}:=by
   ext ⟨P,M⟩;simp only[aE,Finset.union_empty,mF,mem_product,mP,mS,Prod.mk.injEq]
   refine⟨fun⟨_,⟨z,_,D⟩,hM,_⟩ => ?_,fun⟨w,y⟩=>by
    subst w y;simp[zL]⟩
   have o:P=∅:=eM3 fun B hB =>
    let⟨x,hx⟩:=z B hB
    nE2 x (D▸wB ⟨B,hB,hx⟩)
   exact⟨o,Finset.subset_empty.mp (o▸hM)⟩
  rw[this,cS];simp[qZ,qY]
 | q+1,0,Q,S,hQ,hS,hdisj=>by
  rw[card_eq_zero.mp hS];obtain⟨c,e⟩:=yC2 (by omega:0<#Q)
  rw[eh (Finset.disjoint_empty_right Q) (uL2 _ e)];have r : #(Q.erase c)=q:=by rw[cD e,hQ];simp
  simp only[Finset.erase_empty,Finset.powerset_empty,sum_singleton,e,tA2,Finset.sdiff_empty]
  have i:∀ A∈(Q.erase c).powerset,(aE ((Q.erase c)\A) ∅).card=qZ (q - #A) 0
   :=fun A hA=>bQ (q - #A) 0 _ _ (by rw[cQ2 (yP2 hA),r]) rfl (Finset.disjoint_empty_right _)
  rw[sC rfl fun A hA=>by rw[i A hA],cC (Q.erase c) fun k =>
    (if 2≤k then 2 else 1)*qZ (q-k) 0,r]
  rw[qZ,qY]
  exact sC rfl fun k _=>by rw[qZ];ring
 | q,s+1,Q,S,hQ,hS,hdisj=>by
  obtain⟨c,e⟩:=yC2 (by omega:0<#S);have l:c∉Q:=fun h=>D1 hdisj h e
  rw[eh hdisj (uR2 _ e)];have v:Q.erase c=Q:=Finset.erase_eq_of_notMem l
  have u : #(S.erase c)=s:=by rw[cD e,hS];simp
  simp only[l,false_and,↓reduceIte,oX,v]
  have i:∀ A∈Q.powerset,∀ C∈(S.erase c).powerset,(aE (Q\A) ((S.erase c)\C)).card =
    qZ (q - #A) (s - #C):=fun A hA C hC =>
   bQ (q - #A) (s - #C) _ _ (by rw[cQ2 (yP2 hA),hQ]) (by rw[cQ2 (yP2 hC),u])
    (Disjoint.mono sdiff_subset (sdiff_subset.trans (erase_subset c S)) hdisj)
  calc
   ∑ A∈Q.powerset,∑ C∈(S.erase c).powerset,(aE (Q\A) ((S.erase c)\C)).card
    = ∑ A∈Q.powerset,∑ b∈Finset.range (s+1),choose s b*qZ (q - #A) (s-b) :=
    sC rfl fun A hA=>by
     rw[sC rfl fun C hC=>i A hA C hC,cC (S.erase c) fun b =>
       qZ (q - #A) (s-b),u]
   _=qZ q (s+1):=by
    rw[cC Q fun a=>∑ b∈Finset.range (s+1),choose s b*qZ (q-a)
     (s-b),hQ,qZ]
    refine sC rfl fun a _ => ?_
    rw[fU];exact sC rfl fun b _=>by ring
termination_by q s=>q+s
private lemma ei : ∀ n:ℕ,qZ 0 n=qX n
 | 0=>by simp[qZ,qY,qX]
 | n+1=>by
  rw[qZ,qX,Finset.range_one,sum_singleton]
  simp only[Nat.choose_zero_right,oX,Nat.sub_zero];exact sC rfl fun k hk=>by
   have:n-k<n+1:=by omega
   rw[ei (n-k)]
/-- Exact connected overgroup count and qubit EGF. -/
theorem connected_overgroup_count_and_egf {p : ℕ} {d : Fin p → ℕ} (hp : 1 ≤ p)
    (hd : ∀ i, 1 ≤ d i) :
    Fintype.card (MarkedPartition d) =
      connectedOvergroupCount (qubitFactors d).card (quditFactors d).card ∧
    Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) |
        IsCompactOvergroup d G ∧
        IsConnected (G : Set (GeneralLinearGroup (TensorIdx d) ℂ))} =
      connectedOvergroupCount (qubitFactors d).card (quditFactors d).card ∧
    (connectedOvergroupCount (qubitFactors d).card (quditFactors d).card =
        bellNumber (activeFactors d).card ↔ (qubitFactors d).card ≤ 2) ∧
    ([0, 1, 2, 3, 4, 5, 6, 7, 8].map qubitConnectedCount =
      [1, 1, 2, 6, 20, 78, 350, 1732, 9378]) ∧
    PowerSeries.derivative qubitConnectedEGF =
      ((2 : ℚ) • PowerSeries.exp ℚ - 1 - PowerSeries.X) * qubitConnectedEGF ∧
    qubitConnectedEGF =
      PowerSeries.subst
        ((2 : ℚ) • (PowerSeries.exp ℚ - 1) - PowerSeries.X - (1 / 2 : ℚ) • PowerSeries.X ^ 2)
        (PowerSeries.exp ℚ) := by
 have e:zJ d∪zK d=zH d:=by
  ext i;simp only[zJ,zK,zH,mW,mF,mU,tA2];omega
 have be:DJ (zJ d) (zK d) :=D2 fun i J K=>by have:=(F1 J).2;have:=(F1 K).2;omega
 have U:card (zN d) =qZ #(zJ d) #(zK d):=by
  let D:zN d≃↥(aE (zJ d) (zK d)) :=
   {
    toFun:=fun mp=>⟨(mp.1,mp.3),F2 ⟨mem_product.mpr ⟨wP fun B hB=>wP fun i c =>
      e.symm▸mp.2.2.2▸wB ⟨B,hB,c⟩,
      wP fun B hB=>wP fun i c =>e.symm▸mp.2.2.2 ▸wB ⟨B,mp.4 hB,c⟩⟩,
     e.symm▸mp.2,mp.4,fun B hB =>
      ⟨(mp.5 B hB).1,fun i c =>
       F2 ⟨mU i,(mp.5 B hB).2 i c⟩⟩⟩⟩
    invFun:=fun x =>
     {
      blocks:=x.1.1
      bilBlocks:=x.1.2
      isPartition:=e▸(F1 x.2).2.1
      bil_subset:=(F1 x.2).2.2.1
      bil_valid:=fun B hB =>
       ⟨((F1 x.2).2.2.2 B hB).1,fun i c =>
        (F1 (((F1 x.2).2.2.2 B hB).2 c)).2⟩}
    left_inv:=fun _=>mX2 rfl rfl
    right_inv:=fun _=>sX (pE2 rfl rfl)}
  rw[kC D,card_coe,bQ _ _ _ _ rfl rfl be]
 have a1:Nat.card {G:SG (MG (zA d) CC) | zG d G /\IC (G:Set (MG (zA d)
  CC))} =
  qZ #(zJ d) #(zK d):=by
  obtain⟨y,V,_⟩:=connected_overgroup_classification hp hd;let D:zN d ≃
   {G:SG (MG (zA d) CC) // zG d G /\ IC (G:Set (MG (zA d) CC))} :=
   eO (fun mp=>⟨qQ mp,(y mp).1,(y mp).2.2.1⟩)
    ⟨fun a b h=>(V _ (y a).1 (y a).2.2.1).unique rfl (kA Subtype.val h),
     fun⟨G,e2,N⟩=>by obtain⟨mp,h,_⟩:=V G e2 N;exact⟨mp,sX h.symm⟩⟩
  change Nat.card {G:SG (MG (zA d) CC) // zG d G/\IC (G:Set (MG (zA d)
   CC))}=_
  rw[<-Nat.card_congr D,Nat.card_eq_fintype_card,U]
 have a2:qZ #(zJ d) #(zK d) =
  qX #(zH d)↔#(zJ d)<=2:=by
  have ab:(aE ∅ (zH d)).card=qX #(zH d) :=(bQ 0 #(zH d) ∅
   (zH d) rfl rfl (Finset.disjoint_empty_left _)).trans (ei _)
  rw[<-bQ _ _ _ _ rfl rfl be,<-ab]
  have an:aE ∅ (zH d)⊆aE (zJ d) (zK d) :=fun⟨P,M⟩ h=>by
    obtain⟨_,r,cA,F⟩:=F1 h;rw[Finset.empty_union] at r;have E:M=∅:=eM3 fun B hB =>
     let⟨h3,h0⟩:=F B hB
     by have N:=cK2 h0;rw[Finset.card_empty] at N;omega
    subst E;have u:P⊆(zJ d∪zK d).powerset:=fun B hB =>
     wP fun i c =>e.symm▸r.2.2▸wB ⟨B,hB,c⟩
    exact F2 ⟨mem_product.mpr ⟨wP u,wP (qB _)⟩,e.symm▸r,qB _,fun _ h=>fE (nE2 _ h)⟩
  constructor
  · intro d0;have d2:=qS2 an (le_of_eq d0);by_contra eg
    obtain⟨mp,B,bt⟩:=bE.mpr (by omega:3<=#(zJ d))
    have u:mp.1⊆(zJ d∪zK d).powerset:=fun C hC =>
     wP fun i c =>e.symm▸mp.2.2.2▸wB ⟨C,hC,c⟩
    have Y:(mp.1,mp.3)∈aE (zJ d) (zK d) :=F2 ⟨mem_product.mpr ⟨wP
     u,wP (mp.4.trans u)⟩,e.symm▸mp.2,mp.4,fun C hC =>
       ⟨(mp.5 C hC).1,fun i c =>
        F2 ⟨mU i,(mp.5 C hC).2 i c⟩⟩⟩
    rw[<-d2] at Y;obtain⟨h3,h0⟩:=(F1 Y).2.2.2 B bt;have cB:=cK2 h0;rw[Finset.card_empty] at cB;omega
  · intro bb;refine kA Finset.card (sA2 ?_ an)
    rintro⟨P,M⟩ h;obtain⟨_,r,cA,F⟩:=F1 h;have E:M=∅:=eM3 fun B hB=>by
     obtain⟨h3,cf⟩:=F B hB
     have:=cK2 cf;omega
    subst E;rw[e] at r;have u:P⊆(∅∪zH d).powerset:=fun B hB =>
     wP fun i c =>uR2 _ (r.2.2▸wB ⟨B,hB,c⟩)
    exact F2 ⟨mem_product.mpr ⟨wP u,wP (qB _)⟩,by simpa using r,qB _,by simp⟩
 have aA:[0,1,2,3,4,5,6,7,8].map qY =[1,1,2,6,20,78,350,1732,9378]:=by
  have l:qY 0=1:=by simp[qY]
  have o:qY 1=1:=by simp[qY,l]
  have v:qY 2=2:=by simp[qY,rG,l,o]
  have w:qY 3=6:=by norm_num[qY,rG,choose,l,o,v]
  have z:qY 4=20:=by norm_num[qY,rG,choose,l,o,v,w]
  have H:qY 5=78:=by norm_num[qY,rG,choose,l,o,v,w,z]
  have c6:qY 6=350:=by norm_num[qY,rG,choose,l,o,v,w,z,H]
  have c7:qY 7=1732:=by norm_num[qY,rG,choose,l,o,v,w,z,H,c6]
  norm_num[qY,rG,choose,l,o,v,w,z,H,c6,c7]
 set W:PowerSeries ℚ:=(2:ℚ)•PowerSeries.exp ℚ-1-PowerSeries.X
 have aa(k:ℕ):coeff k W =((if 2<=k then (2:ℕ) else 1:ℕ):ℚ)/(k.factorial:ℚ):=by
  simp only[W,map_sub,map_smul,PowerSeries.coeff_exp,aM,qM,xO,PowerSeries.coeff_one,
   PowerSeries.coeff_X]
  rcases k with _|_|k
  · norm_num[factorial]
  · norm_num[factorial]
  · have:2<=k+2:=by omega
    simp[this,div_eq_mul_inv]
 have Z:PowerSeries.derivative xA=W*xA:=by
  ext q;rw[PowerSeries.coeff_derivative,show coeff (q+1) xA=(qY
   (q+1):ℚ)/((q+1).factorial:ℚ) from coeff_mk _
   _,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k m =>
    coeff k W*coeff m xA]
  simp only[aa,xA,coeff_mk,qY,Nat.cast_sum,Nat.cast_mul]
  have ba:(q.factorial:ℚ)≠0:=Z2 (Nat.factorial_ne_zero q)
  have b0:((q+1).factorial:ℚ)=((q+1:ℕ):ℚ)*(q.factorial:ℚ):=by rw[Nat.factorial_succ,Nat.cast_mul]
  rw[b0,show (∑ x∈Finset.range (q+1),((if 2<=x then (2:ℕ) else 1:ℕ):ℚ)*(q.choose x:ℚ)
   *(qY (q-x):ℚ))/(((q+1:ℕ):ℚ)*(q.factorial:ℚ)) *((q:ℚ)+1) =(∑ x∈Finset.range
   (q+1),((if 2<=x then (2:ℕ) else 1:ℕ):ℚ)*(q.choose x:ℚ) *
     (qY (q-x):ℚ))/(q.factorial:ℚ) by
   have eb:((q+1:ℕ):ℚ)≠0:=Z2 (by omega);have he:(q:ℚ)+1=((q+1:ℕ):ℚ):=by push_cast;ring
   rw[he];field_simp[ba,eb],Finset.sum_div]
  refine sC rfl fun k O => ?_
  have bb:k<=q:=Nat.lt_succ_iff.mp (mem_range.mp O)
  have d1:(q.choose k:ℚ)*(k.factorial:ℚ)*((q-k).factorial:ℚ) =
   (q.factorial:ℚ):=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial bb
  have d3:(k.factorial:ℚ)≠0:=Z2 (Nat.factorial_ne_zero k)
  have d4:((q-k).factorial:ℚ)≠0:=Z2 (Nat.factorial_ne_zero _);field_simp[ba,d3,d4];rw[<-d1];ring
 set A:PowerSeries ℚ :=(2:ℚ)•(PowerSeries.exp ℚ-1)-PowerSeries.X-(1/2:ℚ)•PowerSeries.X^2
 have b1:constantCoeff A=0:=by simp[A,PowerSeries.constantCoeff_X]
 have b2:HasSubst A:=HasSubst.of_constantCoeff_zero' b1;have ac:PowerSeries.derivative A=W:=by
  ext k;simp only[A,W,map_sub,map_smul,PowerSeries.coeff_derivative,PowerSeries.coeff_exp,aM,qM,xO,
   PowerSeries.coeff_one,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
  rcases k with _|_|k
  · norm_num[factorial]
  · norm_num[factorial]
  · have hf:((k+3:ℕ).factorial:ℚ)=((k+3:ℕ):ℚ)*((k+2).factorial:ℚ):=by
     exact_mod_cast Nat.factorial_succ (k+2)
    have e1:((k+3:ℕ):ℚ)≠0:=Z2 (by omega);have dm:((k+2).factorial:ℚ)≠0:=Z2 (Nat.factorial_ne_zero _)
    simp only[show k+1+1+1=k+3 by omega,show k+1+1=k+2 by omega,
     show k+3≠0 by omega,show k+3≠1 by omega,show k+3≠2 by omega,
     show k+2≠0 by omega,show k+2≠1 by omega,↓reduceIte,hf]
    have dw:(((k+2:ℕ):ℚ)+1)=((k+3:ℕ):ℚ):=by push_cast;ring
    rw[dw];field_simp[e1,dm];ring
 set G:PowerSeries ℚ:=PowerSeries.subst A (PowerSeries.exp ℚ);have ad:PowerSeries.derivative
  G=W*G:=by
  change PowerSeries.derivative (PowerSeries.subst A (PowerSeries.exp ℚ))=W*G
  rw[PowerSeries.derivative_subst b2,PowerSeries.derivative_exp,ac,xC2]
 have cm:coeff 0 G=1:=by
  rw[PowerSeries.coeff_zero_eq_constantCoeff];dsimp only[G]
  refine(PowerSeries.constantCoeff_subst b2 (PowerSeries.exp ℚ)).trans ?_
  refine(finsum_eq_single (fun k:ℕ =>
   (coeff k (PowerSeries.exp ℚ))•MvPowerSeries.constantCoeff (A^k)) 0
   (fun k O=>by
    have ea:MvPowerSeries.constantCoeff (A^k)=(0:ℚ):=by
     rw[map_pow];change(constantCoeff A)^k=0;rw[b1,zero_pow O]
    rw[ea,sZ4])).trans ?_
  simp[PowerSeries.coeff_exp]
 have cj:coeff 0 xA=1:=by simp[xA,qY]
 have aB:xA=G:=PowerSeries.ext fun q=>Nat.strongRecOn q fun m ef=>by
  rcases m with _|m;· exact cj.trans cm.symm
  have J:=(PowerSeries.coeff_derivative xA m).symm.trans (kA (coeff m) Z)
  have K:=(PowerSeries.coeff_derivative G m).symm.trans (kA (coeff m) ad)
  refine rX (by positivity:((m:ℚ)+1)≠0) (J.trans ((?_:_=_).trans K.symm))
  simp only[PowerSeries.coeff_mul]
  exact sC rfl fun kl e0=>by rw[ef kl.2 (by have:=Finset.mem_antidiagonal.mp e0;omega)]
 exact⟨U,a1,a2,aA,Z,aB⟩
private lemma b8 (G : Type*) [Group G] [FT (SG G)] (h : SS G) : card (SG G)=1 :=
 Fintype.card_eq_one_iff.mpr ⟨⊥,fun H=>lT
  (fun x _=>by rw[@Subsingleton.elim _ h x 1];exact Subgroup.one_mem ⊥) bot_le⟩
private lemma ej {G1 G2 : Type*} [Group G1] [Group G2] [FT G1] [FT G2]
 (a : G1 ≃* G2) :card (SG G1)=card (SG G2) :=
 kC {
   toFun:=fun H:SG G1=>H.map a.toMonoidHom
   invFun:=fun K:SG G2=>K.comap a.toMonoidHom
   left_inv:=fun H=>SetLike.ext fun g =>
    ⟨fun h=>by rcases h with ⟨x,e,i⟩;exact a.injective i▸e,
     fun c=>(⟨g,c,rfl⟩:g∈(H.map a.toMonoidHom).comap a.toMonoidHom)⟩
   right_inv:=fun K=>SetLike.ext fun g =>
    ⟨fun h=>by rcases h with ⟨x,e,rfl⟩;exact e,fun c=>(⟨a.symm g,by simpa using c,by simp⟩ :
      g∈(K.comap a.toMonoidHom).map a.toMonoidHom)⟩}
private lemma el {G : Type*} [Group G] [FT G] (g : G) (o : g ≠ 1)
 (c : ∀ x : G, x = 1 ∨ x = g) :card (SG G)=2:=by
 have i:(⊥ : SG G)≠⊤:=fun h=>o (gB.mp (h.symm▸Subgroup.mem_top g))
 have l(H:SG G):H=⊥∨H=⊤:=by
   by_cases h:g∈H
   · exact oR (eq_top_iff.mpr fun x _=>(c x).elim (fun e=>e▸H.one_mem) (fun e=>e▸h))
   · exact oL (lT (fun x q=>gB.mpr (rR3 (c x) fun e=>h (e▸q))) bot_le)
 exact(kC (eO (fun b:Bool=>if b then (⊤ : SG G) else ⊥)
  ⟨fun a b h=>by cases a<;>cases b<;>simp[i,i.symm] at h ⊢,
   fun H=>(l H).elim (fun e=>⟨false,e.symm⟩) (fun e=>⟨true,e.symm⟩)⟩)).symm.trans
  (Fintype.card_bool)
private lemma bG {p} {d : Fin p → ℕ} (mp : zN d) (e : mp.evenBilBlocks = ∅) : card (SG
 (qC mp))=card (SG (BA mp)) := ej
  {
   toFun:=fun c=>c.perm
   invFun:=fun a=>⟨0,a⟩
   left_inv:=fun⟨_,_⟩=>cX (funext fun B=>fE (nE2 B.1 (e▸B.2))) rfl
   right_inv:=fun _=>rfl
   map_mul':=fun _ _=>rfl}
private lemma cE {p} {d : Fin p → ℕ} (mp : zN d)
 (F : mp.evenBilBlocks = ∅) (D : mp.3 = ∅)
 {B1 B2 : mp.1} (w : B1 ≠ B2) (A : zC d B1.1 = zC d B2.1)
 (q : ∀ C : mp.1, C ≠ B1 → C ≠ B2 → ∀ a ∈ BA mp, a C = C) :
 card (SG (qC mp))=2:=by
 rw[bG mp F];have E:swap B1 B2∈BA mp:=fun C=>⟨by
  by_cases v:C=B1;· subst v;simp[A.symm]
  by_cases o:C=B2;· subst o;simp[A]
  rw[wN v o],by simp[D]⟩
 refine el ⟨swap B1 B2,E⟩ (fun h=>w (by simpa using (cF (kA (fun c:BA mp=>(c.1:_→_)) h) B1).symm))
  fun⟨a,hσ⟩ => ?_
 have v:a B1=B1∨a B1=B2:=by
  by_contra z;obtain⟨r,u⟩:=not_or.mp z;exact r (a.injective (by simpa using (q (a B1) r u a⁻¹
   (Subgroup.inv_mem _ hσ)).symm))
 have o:a B2=B1∨a B2=B2:=by
  by_contra z;obtain⟨r,u⟩:=not_or.mp z;exact u (a.injective (by simpa using (q (a B2) r u a⁻¹
   (Subgroup.inv_mem _ hσ)).symm))
 rcases v with l|l
 · left;refine sX (eX fun C => ?_)
   by_cases e:C=B1;· exact e▸l
   by_cases i:C=B2;· exact i▸rL3 o fun y=>w (a.injective (l.trans y.symm))
   exact q C e i a hσ
 · right;refine sX (eX fun C => ?_)
   by_cases e:C=B1;· subst e;simp[l]
   by_cases i:C=B2
   · subst i;simp[rR3 o fun y=>w (a.injective (l.trans y.symm))]
   rw[q C e i a hσ,wN e i]
private lemma em {p} {d : Fin p → ℕ} (mp : zN d)
 (q : mp.1 = uV.image fun i : Fin p => ({i} : FS (Fin p)))
 (r : mp.3 = ∅) (u : ∀ i j : Fin p, d i = d j) :
 card (SG (BA mp))=card (SG (eV (Fin p))):=by
 let e:Fin p≃mp.1:=eO
  (fun i=>⟨{i},q▸iG _ (mU i)⟩)
  ⟨fun _ _ h=>sJ2 (kA Subtype.val h),fun⟨B,w⟩=>let⟨i,_,hi⟩:=I1 (q▸w);⟨i,sX hi⟩⟩
 let o:eV (Fin p) ≃* BA mp :=
  {
   toFun:=fun c=>⟨e.symm.trans (c.trans e),fun B=>by
   obtain⟨i,rfl⟩:=e.surjective B;have v:∀ j,(e j).1={j}:=fun _=>rfl
   exact⟨by simp only[trans_apply,sA,v,zC,prod_singleton];exact u (c i) i,by simp[r]⟩⟩
   invFun:=fun l=>e.trans (l.1.trans e.symm)
   left_inv:=fun c=>eX fun i=>by simp
   right_inv:=fun l=>sX (eX fun B=>by simp)
   map_mul':=fun c a=>sX (eX fun B=>by simp[Perm.mul_def])}
 exact(ej o).symm
private lemma a8 (e : eV (Fin 3)) : e=1∨e=swap 0 1∨e=swap 0 2∨e=swap 1 2 ∨
 e=swap 0 1*swap 1 2∨e=swap 0 2*swap 1 2:=by
 have h:=e.injective.ne (show (0:Fin 3)≠1 by omega)
 have l:=e.injective.ne (show (0:Fin 3)≠2 by omega)
 have o:=e.injective.ne (show (1:Fin 3)≠2 by omega)
 rcases(by have:=(e 0).2;omega:e 0=0∨e 0=1∨e 0=2) with a|a|a <;>
 rcases(by have:=(e 1).2;omega:e 1=0∨e 1=1∨e 1=2) with b|b|b <;>
 rcases(by have:=(e 2).2;omega:e 2=0∨e 2=1∨e 2=2) with c|c|c
 all_goals first | exact xJ (a.trans b.symm) h | exact xJ (a.trans c.symm) l |
  exact xJ (b.trans c.symm) o | skip
 · exact oL (eX fun i=>by fin_cases i<;>assumption)
 · exact oR (oR (oR (oL (eX fun i=>by fin_cases i<;>assumption))))
 · exact oR (oL (eX fun i=>by fin_cases i<;>assumption))
 · exact oR (oR (oR (oR (oL (eX fun i=>by fin_cases i<;>assumption)))))
 · exact oR (oR (oR (oR (oR (eX fun i=>by fin_cases i<;>assumption)))))
 · exact oR (oR (oL (eX fun i=>by fin_cases i<;>assumption)))
private def aI :Fin 6→SG (eV (Fin 3))
 | 0=>⊥
 | 1=>zpowers (swap 0 1)
 | 2=>zpowers (swap 0 2)
 | 3=>zpowers (swap 1 2)
 | 4=>zpowers (swap 0 1*swap 1 2)
 | 5=>⊤
private lemma bs {G : Type*} [Group G] {g x : G} (o : g * g = 1) : x∈zpowers g↔x=1∨x=g:=by
 refine⟨fun⟨k,c⟩ => ?_,fun h=>by rcases h with rfl|rfl;exacts[⟨(0:ℤ),zpow_zero _⟩,⟨1,zO _⟩]⟩
 have e:g^(2:ℤ)=1:=by exact_mod_cast(by rw[sq];exact o:g^(2:ℕ)=1)
 have a:g^k=g^(k % 2):=by
  conv_lhs=>rw[←Int.mul_ediv_add_emod k 2];rw[zpow_add,zpow_mul,e,one_zpow,oX]
 rcases Int.emod_two_eq_zero_or_one k with i|l
 · exact oL (c▸a.trans (by rw[i,zpow_zero]))
 · exact oR (c▸a.trans (by rw[l,zO]))
private lemma cG {G : Type*} [Group G] {g x : G} (i : g * (g * g) = 1) :
 x∈zpowers g↔x=1∨x=g∨x=g*g:=by
 refine⟨fun⟨k,c⟩ => ?_,fun h=>by
  rcases h with rfl|rfl|rfl;exacts[⟨(0:ℤ),zpow_zero _⟩,⟨1,zO _⟩,⟨(2:ℤ),zpow_two _⟩]⟩
 have e:g^(3:ℤ)=1:=by exact_mod_cast(by rw[pow_succ',sq];exact i:g^(3:ℕ)=1)
 have a:g^k=g^(k % 3):=by
  conv_lhs=>rw[←Int.mul_ediv_add_emod k 3];rw[zpow_add,zpow_mul,e,one_zpow,oX]
 have h0:=Int.emod_nonneg k (by omega:(3:ℤ)≠0);have h1:=Int.emod_lt_of_pos k (by omega:(0:ℤ)<3)
 rcases(by omega:k % 3=0∨k % 3=1∨k % 3=2) with r|r|r
 · exact oL (c▸a.trans (by rw[r,zpow_zero]))
 · exact oR (oL (c▸a.trans (by rw[r,zO])))
 · exact oR (oR (c▸a.trans (by rw[r,zpow_two])))
private lemma cM :Function.Bijective aI:=by
 let t:Fin 3→eV (Fin 3) := ![swap 0 1,swap 0 2,swap 1 2];let c:eV (Fin 3):=t 0*t 2
 have P:c*(c*c)=1:=eX fun x=>by fin_cases x<;>rfl
 have K i:t i*t i=1:=by fin_cases i<;>exact wS _ _
 have D (i:Fin 3):t i≠1:=fun e=>by fin_cases i<;>[cases eF e 0;cases eF e 0;cases eF e 1]
 have X:∀{i j},i≠j→t i≠t j:=fun{i j} h e=>h (by
  fin_cases i<;>fin_cases j<;>first | rfl | cases eF e 0)
 have O i:t i≠c∧t i≠c*c:=⟨fun e=>by
  fin_cases i<;>[cases eF e 1;cases eF e 0;cases eF e 0],
  fun e=>by fin_cases i<;>[cases eF e 0;cases eF e 1;cases eF e 0]⟩
 have J:c≠1:=fun e=>by cases eF e 0
 have E (i j:Fin 3) (h:i≠j):t i∉zpowers (t j) :=fun m=>((bs (K j)).mp m).elim (D i) (X h)
 have M (i:Fin 3):t i∉zpowers c :=fun m=>((cG P).mp m).elim (D i) fun q=>q.elim (O i).1 (O i).2
 have A (i:Fin 3):c∉zpowers (t i) :=fun m=>((bs (K i)).mp m).elim J fun e=>(O i).1 e.symm
 have v (g:eV (Fin 3)):g∈zpowers g:=⟨1,zO g⟩
 have w {l o:eV (Fin 3)} (h0:l 0=o 0) (h1:l 1=o 1) (h2:l 2=o 2):l=o :=
  eX fun x=>by fin_cases x;exacts[h0,h1,h2]
 refine⟨fun a b h => ?_,fun H => ?_⟩
 · have q {g} (ha:g∈aI a) (hb:g∉aI b):a=b:=(hb (h▸ha)).elim
   have r {g} (ha:g∉aI a) (hb:g∈aI b):a=b:=(ha (h.symm▸hb)).elim
   fin_cases a<;>fin_cases b
   exacts[rfl,r (D 0) (v _),r (D 1) (v _),r (D 2) (v _),r J (v _),r J trivial,q (v _) (D 0),rfl,q (v
    _) (E 0 1 nofun),q (v _) (E 0 2 nofun),q (v _) (M 0),r (A 0) trivial,q (v _) (D 1),q (v _) (E 1
    0 nofun),rfl,q (v _) (E 1 2 nofun),q (v _) (M 1),r (A 1) trivial,q (v _) (D 2),q (v _) (E 2 0
    nofun),q (v _) (E 2 1 nofun),rfl,q (v _) (M 2),r (A 2) trivial,q (v _) J,q (v _) (A 0),q (v _)
    (A 1),q (v _) (A 2),rfl,r (M 0) trivial,q trivial J,q trivial (A 0),q trivial (A 1),q trivial (A
    2),q trivial (M 0),rfl]
 · have U:t 1*t 2=c*c∧(t 1*t 2)⁻¹=c:=⟨w rfl rfl rfl,w rfl rfl rfl⟩
   have W:∀ i,t i∈H → c∈H→H=aI 5:=fun i y z=>eq_top_iff.mpr fun u _=>by
    have ha j:t j∈H:=by
     have e:t j=t i∨t j=t i*c∨t j=c*t i:=by
      fin_cases i<;>fin_cases j
      exacts[oL rfl,oR (oR (w rfl rfl rfl)),oR (oL (w rfl rfl rfl)),oR (oL (w rfl rfl rfl)),oL
       rfl,oR (oR (w rfl rfl rfl)),oR (oR (w rfl rfl rfl)),oR (oL (w rfl rfl rfl)),oL rfl]
     rcases e with q|q|q<;>rw[q]
     exacts[y,H.mul_mem y z,H.mul_mem z y]
    rcases a8 u with rfl|rfl|rfl|rfl|rfl|rfl
    exacts[H.one_mem,ha 0,ha 1,ha 2,z,H.mul_mem (ha 1) (ha 2)]
   have V:∀{i j},i≠j→t i∈H→t j∈H → c∈H:=fun{i j} h y hj=>by
    have:t i*t j=c∨(t i*t j)⁻¹=c:=by
     fin_cases i<;>fin_cases j
     exacts[(h rfl).elim,oR (w rfl rfl rfl),oL (w rfl rfl rfl),oL (w rfl rfl rfl),(h rfl).elim,oR (w
      rfl rfl rfl),oR (w rfl rfl rfl),oL (w rfl rfl rfl),(h rfl).elim]
    exact this.elim (fun e=>e▸H.mul_mem y hj) (fun e=>e▸H.inv_mem (H.mul_mem y hj))
   have G:∀ k,(∀ u∈H,u∈aI k)→(aI k≤H)→∃ m,aI m=H :=(fun k h1 h2=>⟨k,lT h2 h1⟩);by_cases z:c∈H
   · by_cases C:∃ i,t i∈H
     · obtain⟨i,y⟩:=C;exact⟨5,(W i y z).symm⟩
     · refine G 4 (fun u h=>(cG P).mpr ?_) (zpowers_le.mpr z)
       rcases a8 u with rfl|rfl|rfl|rfl|rfl|rfl
       exacts[oL rfl,xJ ⟨0,h⟩ C,xJ ⟨1,h⟩ C,xJ ⟨2,h⟩ C,oR (oL rfl),oR (oR U.1)]
   · have N:t 1*t 2∉H:=(fun h=>z (U.2▸H.inv_mem h));by_cases C:∃ i,t i∈H
     · obtain⟨i,y⟩:=C;have F:∀ j,j≠i→t j∉H:=(fun j h hj=>z (V h hj y));fin_cases i
       · refine G 1 (fun u h=>(bs (K 0)).mpr ?_) (zpowers_le.mpr y)
         rcases a8 u with rfl|rfl|rfl|rfl|rfl|rfl
         exacts[oL rfl,oR rfl,xJ h (F 1 nofun),xJ h (F 2 nofun),xJ h z,xJ h N]
       · refine G 2 (fun u h=>(bs (K 1)).mpr ?_) (zpowers_le.mpr y)
         rcases a8 u with rfl|rfl|rfl|rfl|rfl|rfl
         exacts[oL rfl,xJ h (F 0 nofun),oR rfl,xJ h (F 2 nofun),xJ h z,xJ h N]
       · refine G 3 (fun u h=>(bs (K 2)).mpr ?_) (zpowers_le.mpr y)
         rcases a8 u with rfl|rfl|rfl|rfl|rfl|rfl
         exacts[oL rfl,xJ h (F 0 nofun),xJ h (F 1 nofun),oR rfl,xJ h z,xJ h N]
     · refine G 0 (fun u h=>gB.mpr ?_) bot_le
       rcases a8 u with rfl|rfl|rfl|rfl|rfl|rfl
       exacts[rfl,xJ ⟨0,h⟩ C,xJ ⟨1,h⟩ C,xJ ⟨2,h⟩ C,xJ h z,xJ h N]
private lemma en :card (SG (eV (Fin 3)))=6 := (kC (eO aI cM)).symm.trans (kF 6)
private def eo {G : Type*} [Group G] (z u : G) (c : z * z = 1)
 (l : u * u = 1 ∨ u * u = z) (e : u * z = z * u) :SG G where
 carrier:={x | x=1∨x=z∨x=u∨x=z*u}
 one_mem':=oL rfl
 mul_mem':=fun{x y} hx hy=>by
  have i a:z*(z*a)=a:=by rw[←aX,c,oX]
  have o:u*(z*u)=z*(u*u):=(by rw[←aX,e,aX]);change x*y=1∨x*y=z∨x*y=u∨x*y=z*u
  rcases l with h|h<;>rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
   simp only[oX,xO,aX,o,e,h,c,i,or_true,true_or]
 inv_mem':=fun{x} hx=>by
  have r:z⁻¹=z:=iR2 c;have i:∀ a,z*(z*a)=a:=fun a=>by rw[←aX,c,oX]
  have q:u⁻¹=u∨u⁻¹=z*u:=l.imp iR2 fun h=>iL2 (by rw[aX,h,c])
  change x⁻¹=1∨x⁻¹=z∨x⁻¹=u∨x⁻¹=z*u
  rcases q with h|h<;>rcases hx with rfl|rfl|rfl|rfl <;>
   simp only[inv_one,iR3,h,r,aX,e,i,or_true,true_or]
private def ae :Fin 4→eV (Fin 4) := ![1,swap 0 3*swap 1 2, swap 1 3*swap 0 2,swap 2 3*swap 0 1]
private def aC :Fin 4→Fin 4→Fin 4 := ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]
private def aw (a : eV (Fin 3)) (i : Fin 4) :Fin 4 := if h:i=0 then 0 else (a ⟨i.1-1,by omega⟩).succ
private def ai :eV (Fin 3) →* eV (Fin 4) where
 toFun a :={
   toFun:=fun x=>if h:x.1<3 then ⟨(a ⟨x.1,h⟩).1,by omega⟩ else 3
   invFun:=fun x=>if h:x.1<3 then ⟨(a.symm ⟨x.1,h⟩).1,by omega⟩ else 3
   left_inv:=fun x=>by fin_cases x<;>simp
   right_inv:=fun x=>by fin_cases x<;>simp}
 map_one':=eX fun x=>by fin_cases x<;>rfl
 map_mul' a c:=eX fun x=>by fin_cases x<;>simp
private def ar (g : eV (Fin 4)) :Fin 4 := if g 3=3 then 0 else if g 3=0 then 1 else if g 3=1 then 2
 else 3
private lemma cO : fJ ae ∧ (∀ i j,ae i*ae j=ae (aC i j)) ∧ (∀ i,ae i*ae i=1) ∧ (∀ i,(ae i)⁻¹=ae i) ∧
 (∀ l i,ai l*ae i*(ai l)⁻¹=ae (aw l i)) ∧ (∀{i j l o},ae i*ai l=ae j*ai o→i=j∧l=o) ∧ (∀ i l j o,ae
 i*ai l*(ae j*ai o) = ae (aC i (aw l j))*ai (l*o)) ∧ (∃ c:eV (Fin 4) →* eV (Fin 3), (∀ g,g=ae (ar
 g)*ai (c g)) ∧
  (∀ l,c (ai l)=l)∧(∀ i,c (ae i)=1)):=by
 have J:fJ ae:=fun i j h=>by
  have K:=eF h 3;fin_cases i<;>fin_cases j<;>first | rfl | cases K
 have C i j:ae i*ae j=ae (aC i j):=by
  fin_cases i<;>fin_cases j<;>exact eX fun x=>by fin_cases x<;>rfl
 have A i:ae i*ae i=1:=by rw[C];fin_cases i<;>rfl
 have G i:(ae i)⁻¹=ae i:=iR2 (A i);have F l i:ai l*ae i*(ai l)⁻¹=ae (aw l i):=by
  rcases a8 l with rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases i<;>exact eX fun x=>by fin_cases x<;>rfl
 have v:∀{i j l o},ae i*ai l=ae j*ai o→i=j∧l=o :=fun{i j l o} h=>by
   have M:=eF h 3
   have H:i=j:=by fin_cases i<;>fin_cases j<;>first | rfl | cases M
   subst H;refine⟨rfl,eX fun a=>fX ?_⟩
   simpa[ai] using kA Fin.val (eF (mul_left_cancel h) ⟨a.1,by omega⟩)
 have E i l j o:ae i*ai l*(ae j*ai o) =ae (aC i (aw l j))*ai (l*o):=by
  calc
   ae i*ai l*(ae j*ai o) = ae i*(ai l*ae j*(ai l)⁻¹)*(ai l*ai o):=by group
   _=ae (aC i (aw l j))*ai (l*o):=by rw[F,←aX,C,aX,map_mul]
 have D(g:eV (Fin 4)):∃ l,g=ae (ar g)*ai l:=by
  let h:=ae (ar g)*g
  have u:h 3=3:=by dsimp[h,ar];generalize g 3=y;fin_cases y<;>rfl
  have w:∀ f:eV (Fin 4),f 3=3→∀ a:Fin 3,(f ⟨a.1,by omega⟩).1<3 :=fun f r a=>by
    have:f ⟨a.1,by omega⟩≠3:=fun e =>
     (fun q=>by
      have:=kA Fin.val q;dsimp at this;omega:(⟨a.1,by
      omega⟩:Fin 4)≠3) (f.injective (e.trans r.symm))
    have:=(f ⟨a.1,by omega⟩).2;omega
  refine⟨⟨fun a=>⟨(h ⟨a.1,by
   omega⟩).1,w h u a⟩,fun a=>⟨(h.symm ⟨a.1,by
   omega⟩).1,w h.symm (by
   simpa using kA h.symm u.symm) a⟩,fun a=>fX (by simp),fun a=>fX (by simp)⟩,?_⟩
  have N:h=ai ⟨fun a=>⟨(h ⟨a.1,by
   omega⟩).1,w h u a⟩,fun a=>⟨(h.symm ⟨a.1,by
   omega⟩).1,w h.symm (by
   simpa using kA h.symm u.symm) a⟩,fun a=>fX (by simp),fun a=>fX (by simp)⟩ :=
   eX fun x=>by fin_cases x<;>simp[ai,u]
  rw[←N,←aX,A,oX]
 let z:eV (Fin 4)→eV (Fin 3):=fun g=>(D g).choose
 have r g:g=ae (ar g)*ai (z g):=(D g).choose_spec;let c:eV (Fin 4) →* eV (Fin 3) :=
  {
   toFun:=z
   map_one':=(v (show ae _*_=ae 0*ai 1 by simpa[ae] using (r 1).symm)).2
   map_mul':=fun g h=>(v (by
    have e:=r (g*h);conv_lhs at e=>rw[r g,r h,E]
    exact e.symm)).2}
 exact⟨J,C,A,G,F,v,E,c,r,fun l=>(v (show ae (ar (ai l))*ai (z (ai l))=ae 0*ai l by
   rw[←r];simp[ae])).2,
  fun i=>(v (show ae (ar (ae i))*ai (z (ae i))=ae i*ai 1 by
   rw[←r];simp)).2⟩
private lemma fx (S0 : FS (SG (eV (Fin 4))))
 (a1 : ∀ H, H ∈ S0 ↔ ∀ b : Fin 3, ae b.succ ∈ H ↔ b = 0) :#S0=3:=by
 classical
 obtain⟨Z,z,M,ab,Y,U,_,l,a2,_,_⟩:=cO
 have aa(H:SG (eV (Fin 4))):(∀ b:Fin 3,ae b.succ∈H↔b=0) ↔(ae 1∈H∧∀ c:Fin 3,c≠0 → ae c.succ∉H):=⟨fun
  h=>⟨(h 0).mpr rfl,fun c r m=>r ((h c).mp m)⟩,fun⟨h1,hn⟩ b=>⟨fun m=>bK fun D=>hn b D m,fun
  e=>e▸h1⟩⟩
 let a:=ai (swap 1 2);let b:=ae 2*a;have W:a*a=1:=by rw[←map_mul,wS,map_one]
 have X i:a*ae i=ae (aw (swap 1 2) i)*a:=by simpa[a,aX] using kA (· * a) (Y (swap 1 2) i)
 have aB:b*b=ae 1:=by dsimp[b];rw[aX,←aX a,X 2,aX,W,xO,z];rfl
 let K0:=zpowers (ae 1);let Ka:=eo (ae 1) a (M 1) (oL W) (by rw[X 1];rfl)
 let Kb:=eo (ae 1) b (M 1) (oR aB)
  (by dsimp[b];rw[←aX,z,aX,X 1,←aX,z];rfl)
 have N:∀ x,x∈K0↔x=1∨x=ae 1:=fun _=>bs (M 1)
 have w:∀ i u,ae i≠ae u*a:=fun i u e=>by
  have:=eF (U (show ae i*ai 1=ae u*ai (swap 1 2) by
   simpa[a] using e)).2 1;simp at this
 have E:∀ c:Fin 3,c≠0 → ae c.succ≠1∧ae c.succ≠ae 1:=fun c r =>
  ⟨Z.ne (succ_ne_zero c),fun e=>r (Fin.succ_inj.mp (Z e))⟩
 have an:S0={K0,Ka,Kb}:=fE2 fun H =>
  ⟨fun hH=>by
   obtain⟨G,C⟩:=(aa H).mp ((a1 H).mp hH)
   have V:∀ g∈H,g=1∨g=ae 1∨g=a∨g=ae 1*a∨g=b∨g=ae 1*b :=fun g O=>by
     have F:ae (aw (l g) 1)∈H:=by
      have J:g*ae 1*g⁻¹=ae (aw (l g) 1):=by
       have hr:ae (ar g)*ai (l g)*ae 1 *((ai (l g))⁻¹*ae (ar g)) =ae (ar g)*(ai (l g)*ae 1*(ai (l
        g))⁻¹) *
         ae (ar g):=by simp only[aX]
       conv_lhs=>rw[a2 g]
       rw[iR3,ab,hr,Y,z,z]
       generalize aw (l g) 1=j;generalize ar g=i
       fin_cases i<;>fin_cases j<;>rfl
      exact J▸H.mul_mem (H.mul_mem O G) (H.inv_mem O)
     have v:=a2 g;generalize ar g=i at v;generalize l g=o at v F
     rcases a8 o with rfl|rfl|rfl|rfl|rfl|rfl
     · rw[map_one,xO] at v;fin_cases i
       exacts[oL v,oR (oL v),(C 1 (by omega) (v▸O)).elim,(C 2 (by omega) (v▸O)).elim]
     · exact(C 1 (by omega) F).elim
     · exact(C 2 (by omega) F).elim
     · fin_cases i;exacts[oR (oR (oL (by
        simpa[a,ae] using v))),oR (oR (oR (oL v))),oR (oR (oR (oR (oL v)))),oR (oR (oR (oR (oR (by
        rw[v];dsimp[b];rw[←aX,z];rfl)))))]
     · exact(C 1 nofun F).elim
     · exact(C 2 nofun F).elim
   have aA:a∈H→b∈H→False:=fun A D=>C 1 (by omega) (by simpa[b,aX,W] using H.mul_mem D A)
   have b1:∀{u x},x=ae 1*u→x∈H→u∈H:=fun J q=>by simpa[J,←aX,M] using H.mul_mem G q
   have y:∀{u x},u∉H→(x=u∨x=ae 1*u)→x∈H→False :=fun P h q=>P (h.elim (· ▸ q) (b1 · q))
   have ad:∀{u} (K:SG _),(∀ x,x∈K↔x=1∨x=ae 1∨x=u∨x=ae 1*u) →
    u∈H→(∀ x∈H,x∈K)→H=K:=fun K hK P hl=>lT hl fun x q=>by
    rcases(hK x).mp q with rfl|rfl|rfl|rfl;exacts[H.one_mem,G,P,H.mul_mem G P]
   simp only[mN,mS];by_cases A:a∈H
   · exact oR (oL (ad Ka (fun _=>Iff.rfl) A fun x q=>by
      have nb:b∉H:=aA A;rcases V x q with h|h|h|h|h|h
      exacts[oL h,oR (oL h),oR (oR (oL h)),oR (oR (oR h)),(y nb (oL h) q).elim,(y nb (oR h)
       q).elim]))
   · by_cases D:b∈H
     · exact oR (oR (ad Kb (fun _=>Iff.rfl) D fun x q=>by
        rcases V x q with h|h|h|h|h|h
        exacts[oL h,oR (oL h),(y A (oL h) q).elim,(y A (oR h) q).elim,oR (oR (oL h)),oR (oR (oR
         h))]))
     · exact oL (lT (fun x q=>(N x).mpr (by
        rcases V x q with h|h|h|h|h|h
        exacts[oL h,oR h,(y A (oL h) q).elim,(y A (oR h) q).elim,(y D (oL h) q).elim,(y D (oR h)
         q).elim]))
        (zpowers_le.mpr G)),
   fun h=>(a1 H).mpr ((aa H).mpr (by
    rcases N1 h with rfl|h
    · exact⟨⟨1,zO _⟩,fun c r m =>
       ((N _).mp m).elim (E c r).1 (E c r).2⟩
    · rcases N1 h with rfl|h
      · exact⟨oR (oL rfl),fun c r m=>by
         rcases m with e|e|e|e
         exacts[(E c r).1 e,(E c r).2 e,w _ 0 (by rw[e];simp[ae]),w _ 1 e]⟩
      · rw[S1 h];exact⟨oR (oL rfl),fun c r m=>by
         rcases m with e|e|e|e
         exacts[(E c r).1 e,(E c r).2 e,w _ 2 e,w _ 3 (by rw[e];dsimp[b];rw[←aX,z];rfl)]⟩))⟩
 have ac:a∈Ka:=oR (oR (oL rfl));have b0:b∈Kb:=oR (oR (oL rfl));rw[an,cN (by
  simp only[mN,mS,not_or];refine⟨fun e => ?_,fun e => ?_⟩
  · rcases(N a).mp (e▸ac) with h|h
    exacts[w 0 0 (by simpa[ae] using h.symm),w 1 0 (by simpa[ae] using h.symm)]
  · rcases(N b).mp (e▸b0) with h|h
    exacts[w 0 2 (by simpa[ae,b] using h.symm),w 1 2 h.symm]),
  cN (by
   rw[mS];intro e;rcases(show a∈Kb from e▸ac) with h|h|h|h
   · exact w 0 0 (by simpa[ae] using h.symm)
   · exact w 1 0 (by simpa[ae] using h.symm)
   · cases(U (show ae 0*a=ae 2*a by simpa[b,ae] using h)).1
   · cases(U (show ae 0*a=ae 3*a by
      have J:ae 1*b=ae 3*a:=by dsimp[b];rw[←aX,z];rfl
      change 1*a=ae 3*a;rw[oX];exact h.trans J)).1),
  cS]
private lemma fy (l : eV (Fin 4) →* eV (Fin 3)) (ad : ∀ g, g = ae (ar g) * ai (l g))
 (hπl : ∀ o, l (ai o) = o) (hπv : ∀ i, l (ae i) = 1)
 (Sbot : Fin 6 → FS (SG (eV (Fin 4))))
 (G : ∀ k H, H ∈ Sbot k ↔ (∀ b : Fin 3, ae b.succ ∉ H) ∧ H.map l = aI k) :
 #(Sbot 0)=1∧#(Sbot 1)=2∧#(Sbot 2)=2∧#(Sbot 3)=2 ∧#(Sbot 4)=4∧#(Sbot 5)=4:=by
 classical
 obtain⟨N,_,_,_,_,aa,M,_⟩:=cO
 have an:∀ b:Fin 3,ae b.succ∉(⊥ : SG (eV (Fin 4))):=fun b h =>N.ne (succ_ne_zero b) (gB.mp h)
 have P:∀{H:SG (eV (Fin 4))},(∀ b:Fin 3,ae b.succ∉H) →∀ g∈H,l g=1 → g=1:=fun hn g u X=>by
  have Y:g=ae (ar g):=by simpa[X] using ad g
  generalize ar g=i at Y;fin_cases i;exacts[Y,xJ (Y▸u) (hn 0),xJ (Y▸u) (hn 1),xJ (Y▸u) (hn 2)]
 have a2:∀{H1 H2:SG _},(∀ b:Fin 3,ae b.succ∉H1) →(∀ b:Fin 3,ae b.succ∉H2)→H1.map l=H2.map
  l→H1≤H2→H1=H2 :=
  fun{H1 H2} _ n2 he hle=>lT hle fun g u=>by
   obtain⟨k,F,ek⟩:l g∈H1.map l:=he.symm▸⟨g,u,rfl⟩
   exact(eq_of_mul_inv_eq_one (P n2 _ (H2.mul_mem u (H2.inv_mem (hle F))) (by simp[ek]))).symm▸F
 have a1{k:Fin 6} (o:eV (Fin 3)) (F:aI k=zpowers o) (S:FS (Fin 4)) (hS:∀ i,i∈S↔∀ b:Fin 3,ae
  b.succ∉zpowers (ae i*ai o)):#(Sbot k)=#S:=by
  have O i:(zpowers (ae i*ai o)).map l=aI k:=by rw[F,MonoidHom.map_zpowers,map_mul,hπv,hπl,oX]
  refine(kB (fun i _=>zpowers (ae i*ai o)) (fun i Z=>(G k _).mpr ⟨(hS i).mp Z,O i⟩)
   (fun i Z j _ he=>by
    have E:ae j*ai o∈zpowers (ae i*ai o) :=he▸mZ3 (ae j*ai o)
    exact(aa (eq_of_mul_inv_eq_one (P ((hS i).mp Z) _ (Subgroup.mul_mem _ E (Subgroup.inv_mem _ (mZ3
     _))) (by simp[hπv])))).1.symm)
   (fun H hH => ?_)).symm
  obtain⟨c0,bt⟩:=(G k H).mp hH;obtain⟨g,u,eg⟩:o∈H.map l:=bt.symm▸F.symm▸mZ3 o
  have hle:zpowers (ae (ar g)*ai o)≤H :=zpowers_le.mpr ((by simpa[eg] using ad g:g=_)▸u)
  have E:ar g∈S:=(hS _).mpr fun b D=>c0 b (hle D)
  exact⟨ar g,E,a2 ((hS _).mp E) c0 ((O _).trans bt.symm) hle⟩
 have ba : #(Sbot 0)=1:=wO3 ⟨⊥,fE2 fun H=>by
  simp only[G 0,mS,aI];exact⟨fun⟨hn,E⟩=>(a2 an hn (by simp[E]) bot_le).symm,fun e=>e▸⟨an,by simp⟩⟩⟩
 have ab:∀(k:Fin 6) (a:Fin 3) (o:eV (Fin 3)),aI k=zpowers o → o*o=1 → o≠1 →(∀ i,aC i (aw o
  i)=0↔i=0∨i=a.succ)→#(Sbot k)=2 :=
  fun k a o F hσ2 hσ1 hfix=>(a1 o F {0,a.succ} fun i=>by
   have c1:ae i*ai o*(ae i*ai o)=ae (aC i (aw o i)):=by rw[M,hσ2,map_one,xO]
   refine⟨fun Z b D => ?_,fun h=>bK fun cA => ?_⟩
   · have W:=(hfix i).mpr (by simpa using Z);rcases(bs (c1.trans (by rw[W];rfl))).mp D with e|e
     · exact N.ne (succ_ne_zero b) e
     · exact hσ1 (aa (show ae b.succ*ai 1=_ by simpa using e)).2.symm
   · have d4:(aC i (aw o i)).1≠0:=fun e =>
      cA (by simpa using (hfix i).mp (fX e))
     let b:Fin 3:=⟨(aC i (aw o i)).1-1,by have:=(aC i (aw o i)).2;omega⟩
     have D:ae b.succ=ae (aC i (aw o i)):=kA ae (fX (by dsimp[b];omega))
     exact h b (D▸c1▸Subgroup.mul_mem _ (mZ3 _) (mZ3 _))).trans (cR (succ_ne_zero a).symm)
 have b2(a:Fin 3) (o:eV (Fin 3)):(∀ i:Fin 4,aC i (aw o i)=0↔i=0∨i=a.succ) ↔(aC 0 (aw o 0)=0∧(aC 1
  (aw o 1)=0↔(1:Fin 4)=a.succ) ∧(aC 2 (aw o 2)=0↔(2:Fin 4)=a.succ) ∧(aC 3 (aw o 3)=0↔(3:Fin
  4)=a.succ)):=⟨fun h=>⟨(h 0).mpr (oL rfl),by
  simpa using h 1,by simpa using h 2,by simpa using h 3⟩,
   fun⟨W,X,h2,h3⟩ i=>by fin_cases i<;>simp[W,X,h2,h3]⟩
 have c3:=ab 1 2 (swap 0 1) rfl (wS 0 1)
  (fun e=>by cases eF e 0) ((b2 2 _).mpr (by simp[aC,aw,swap_apply_def]))
 have c4:=ab 2 1 (swap 0 2) rfl (wS 0 2)
  (fun e=>by cases eF e 0) ((b2 1 _).mpr (by simp[aC,aw,swap_apply_def]))
 have c5:=ab 3 0 (swap 1 2) rfl (wS 1 2)
  (fun e=>by cases eF e 1) ((b2 0 _).mpr (by simp[aC,aw,swap_apply_def]))
 have c6 : #(Sbot 4)=4:=by
  let c:eV (Fin 3):=swap 0 1*swap 1 2
  refine(a1 c rfl uV fun i=>⟨fun _ b D => ?_,fun _=>mU i⟩).trans (by simp)
  have cf:c*(c*c)=1:=eX fun x=>by fin_cases x<;>rfl
  have h3:ae i*ai c*(ae i*ai c*(ae i*ai c))=1:=by
   rw[M,M,cf,map_one,xO]
   have:aC i (aw c (aC i (aw c i)))=0:=by fin_cases i<;>simp[aC,aw,c,swap_apply_def]
   rw[this];rfl
  rcases(cG h3).mp D with e|e|e
  · exact N.ne (succ_ne_zero b) e
  · cases eF (aa (show ae b.succ*ai 1=_ by simpa using e)).2 0
  · rw[M] at e;cases eF (aa (show ae b.succ*ai 1=ae _*ai (c*c) by
     simpa using e)).2 0
 have c7 : #(Sbot 5)=4:=by
  let J:Fin 4→SG (eV (Fin 4)):=fun x =>
   {
    carrier:={g | g x=x},one_mem':=rfl
    mul_mem':=fun{a b} ha D=>by change a (b x)=x;rw[D,ha]
    inv_mem':=fun{a} ha=>a.injective (by
     change a (a.symm x)=a x;rw[aS a,ha])}
  have ac x:J x∈Sbot 5:=by
   refine(G 5 (J x)).mpr ⟨fun b h => ?_,eq_top_iff.mpr fun o _ => ?_⟩
   · change ae b.succ x=x at h;fin_cases b<;>fin_cases x<;>cases h
   · let j:Fin 4:=if hx:x.1<3 then aC ⟨x.1+1,by omega⟩ (o ⟨x.1,hx⟩).succ else 0
     have cj:(ae j*ai o) x=x:=by
      dsimp only[j]
      rcases a8 o with rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases x<;>rfl
     exact⟨ae j*ai o,cj,by rw[map_mul,hπv,oX,hπl]⟩
  have aA:fJ J:=fun x y h=>bK fun cm=>by
   obtain⟨z,zx,zy⟩:∃ z:Fin 4,z≠x∧z≠y:=by
    by_cases W:(0:Fin 4)≠x∧(0:Fin 4)≠y;· exact⟨0,W⟩
    by_cases X:(1:Fin 4)≠x∧(1:Fin 4)≠y;· exact⟨1,X⟩
    exact⟨2,fun e=>by omega,fun e=>by omega⟩
   have E:swap y z∈J x:=wN cm zx.symm;rw[h] at E;exact zy ((wL y z).symm.trans E)
  have cB:Sbot 5=uV.image J:=fE2 fun H =>
   ⟨fun hH=>by
    obtain⟨aB,O⟩:=(G 5 H).mp hH;have be:∀ r:eV (Fin 3),∃ g∈H,l g=r∧g=ae (ar g)*ai r :=fun r=>by
      obtain⟨g,u,hp⟩:r∈H.map l:=O.symm▸Subgroup.mem_top r;exact⟨g,u,hp,by simpa[hp] using ad g⟩
    obtain⟨A,b0,U,e1⟩:=be (swap 0 1);obtain⟨C,b1,V,e2⟩:=be (swap 1 2)
    have i1:aC (ar A) (aw (swap 0 1) (ar A))=0:=N (by
     have q:=P aB _ (H.mul_mem b0 b0) (by simp[U])
     rwa [e1,M,wS,map_one,xO] at q)
    have i2:aC (ar C) (aw (swap 1 2) (ar C))=0:=N (by
     have q:=P aB _ (H.mul_mem b1 b1) (by simp[V])
     rwa [e2,M,wS,map_one,xO] at q)
    obtain⟨x,d2,d3⟩:∃ x:Fin 4,A x=x∧C x=x:=by
     rw[e1,e2];generalize ar A=a at i1 ⊢;generalize ar C=b at i2 ⊢
     have c2:a=0∨a=3:=by fin_cases a;exacts[oL rfl,xJ i1 nofun,xJ i1 nofun,oR rfl]
     have ba:b=0∨b=1:=by fin_cases b;exacts[oL rfl,oR rfl,xJ i2 nofun,xJ i2 nofun]
     rcases c2 with rfl|rfl<;>rcases ba with rfl|rfl
     exacts[⟨3,rfl,rfl⟩,⟨2,rfl,rfl⟩,⟨0,rfl,rfl⟩,⟨1,rfl,rfl⟩]
    have bb:H≤J x:=fun g u=>by
     let K:=H⊓J x;have k1:A∈K:=⟨b0,d2⟩;have k2:C∈K:=⟨b1,d3⟩;obtain⟨w,⟨d0,d1⟩,hwp⟩:∃ w∈K,l w=l g:=by
      rcases a8 (l g) with e|e|e|e|e|e<;>rw[e]
      exacts[⟨1,K.one_mem,map_one l⟩,⟨A,k1,U⟩,⟨A*C*A,K.mul_mem (K.mul_mem k1 k2) k1,by
       simp only[map_mul,U,V];ext y;fin_cases y<;>rfl⟩,⟨C,k2,V⟩,⟨A*C,K.mul_mem k1 k2,by
       simp[U,V]⟩,⟨C*A,K.mul_mem k2 k1,by simp only[map_mul,U,V];ext y;fin_cases y<;>rfl⟩]
     exact(eq_of_mul_inv_eq_one (P aB _ (H.mul_mem u (H.inv_mem d0)) (by simp[hwp])))▸d1
    exact I2 ⟨x,mU x,(a2 aB ((G 5 _).mp (ac x)).1 (O.trans ((G 5 _).mp (ac x)).2.symm) bb).symm⟩,
    fun h=>by obtain⟨x,_,rfl⟩:=I1 h;exact ac x⟩
  rw[cB,cJ2 _ aA,cU,kF]
 exact⟨ba,c3,c4,c5,c6,c7⟩
private lemma fC :card (SG (eV (Fin 4)))=30:=by
 classical
 obtain⟨_,Z,a1,_,X,_,_,c,E,hπl,hπv⟩:=cO;let Sfull:=uV.filter fun H:SG (eV (Fin 4))=>∀ i,ae i∈H
 let Smid (a:Fin 3):=uV.filter fun H:SG (eV (Fin 4)) =>∀ b:Fin 3,ae b.succ∈H↔b=a
 let Sbot (k:Fin 6):=uV.filter fun H:SG (eV (Fin 4)) =>(∀ b:Fin 3,ae b.succ∉H)∧H.map c=aI k
 have V : #Sfull=6:=by
  rw[←en,←cU]
  refine kB (fun H _=>H.map c) (fun _ _=>mU _) (fun H1 m1q H2 m2q he=>SetLike.ext fun g => ?_)
   (fun K _=>⟨K.comap c,F2 ⟨mU _,fun i=>by
    change c (ae i)∈K;rw[hπv];exact K.one_mem⟩,
    Subgroup.ext fun l=>⟨fun⟨g,D,e⟩=>e▸D,fun hσ=>⟨ai l,by change c _∈K;rwa [hπl],hπl l⟩⟩⟩)
  have N:∀{A B:SG (eV (Fin 4))},(∀ i,ae i∈A)→(∀ i,ae i∈B) →
   A.map c=B.map c → g∈A → g∈B:=fun{A B} aA aB e D=>by
   obtain⟨k,q,G⟩:c g∈B.map c:=e▸⟨g,D,rfl⟩;have hl:ai (c g)∈B:=G▸by
    have w:=B.mul_mem (aB (ar k)) q
    rw[show ae (ar k)*k=ae (ar k)*(ae (ar k)*ai (c k)) from kA _ (E k),←aX,a1,oX] at w;exact w
   simpa[←E g] using B.mul_mem (aB (ar g)) hl
  exact⟨N (F1 m1q).2 (F1 m2q).2 he,N (F1 m2q).2 (F1 m1q).2 he.symm⟩
 have U(a:Fin 3):#(Smid a)=#(Smid 0):=by
  let r:SG (eV (Fin 4))→SG (eV (Fin 4)) :=
   fun H=>H.map (MulAut.conj (ai (swap 0 a))).toMonoidHom
  have F H:r (r H)=H:=by
   have O k:(MulAut.conj (ai (swap 0 a))) ((MulAut.conj (ai (swap 0 a))) k)=k:=by
    simp only[MulAut.conj_apply,←map_inv,Equiv.swap_inv]
    rw[←aX,←aX,←map_mul,wS,map_one,oX,aX,←map_mul,wS,map_one,xO]
   ext g;simp only[r,Subgroup.mem_map,MulEquiv.coe_toMonoidHom]
   exact⟨fun⟨_,⟨k,q,e1⟩,e2⟩=>by rwa [←e2,←e1,O],fun D=>⟨_,⟨g,D,rfl⟩,O g⟩⟩
  have P:∀{x y:Fin 3},swap 0 a x=y→∀ H∈Smid x,r H∈Smid y :=fun{x y} hxy H hH=>F2 ⟨mU _,fun b=>by
    have C:=(F1 hH).2 (swap 0 a b)
    have a2:aw (swap 0 a) (swap 0 a b).succ=b.succ:=by fin_cases a<;>fin_cases b<;>rfl
    have b2:ae b.succ∈r H↔ae (swap 0 a b).succ∈H:=by
     rw[←a2,←X];exact⟨fun⟨k,q,G⟩=>by
      have e:k=ae (swap 0 a b).succ:=by
       have:=kA (fun u=>(ai (swap 0 a))⁻¹*u *ai (swap 0 a)) G
       simpa[MulAut.conj_apply,aX] using this
      exact e▸q,
      fun q=>⟨_,q,rfl⟩⟩
    rw[b2,C,←hxy];exact⟨fun e=>by simpa using kA (swap 0 a) e,fun e=>by rw[e,swap_apply_self]⟩⟩
  exact kB (fun H _=>r H) (P (wR 0 a)) (fun H1 _ H2 _ e=>by rw[←F H1,e,F H2])
   (fun H hH=>⟨r H,P (wL 0 a) H hH,F H⟩)
 have W : #(Smid 0)=3:=fx (Smid 0) fun _=>by simp[Smid]
 obtain⟨aa,ab,ac,ad,an,b0⟩:=fy c E hπl hπv Sbot fun _ _=>by simp[Sbot]
 have Y:(uV:FS (SG (eV (Fin 4)))) =Sfull∪(uV.biUnion Smid∪uV.biUnion Sbot):=fE2 fun H=>by
  simp only[mU,mW,mB,tA2,true_iff,Sfull,Smid,Sbot,mF];by_cases he:∃ a:Fin 3,ae a.succ∈H
  · obtain⟨a,z⟩:=he;by_cases o:∃ b:Fin 3,b≠a∧ae b.succ∈H
    · obtain⟨b,b1,C⟩:=o;refine oL fun i => ?_
      have h3:ae (aC a.succ b.succ)∈H:=Z a.succ b.succ▸H.mul_mem z C
      fin_cases a<;>fin_cases b<;>first | exact xJ rfl b1 |
       (fin_cases i;exacts[H.one_mem,by assumption,by assumption,by assumption])
    · exact oR (oL ⟨a,fun b =>
       ⟨fun C=>bK fun h=>o ⟨b,h,C⟩,fun e=>e▸z⟩⟩)
  · obtain⟨k,q⟩:=cM.2 (H.map c);exact oR (oR ⟨k,fun b C=>he ⟨b,C⟩,q.symm⟩)
 have ba:DJ Sfull (uV.biUnion Smid∪uV.biUnion Sbot) :=D2 fun H w o=>by
   have J:=(F1 w).2;simp only[mW,mB,Smid,Sbot,mF,mU,tA2] at o;rcases o with ⟨a,z⟩|⟨_,M,_⟩
   · have:=((z 0).mp (J 1)).trans ((z 1).mp (J 2)).symm;cases this
   · exact M 0 (J 1)
 have bb:DJ (uV.biUnion Smid) (uV.biUnion Sbot) :=D2 fun H w o=>by
   simp only[mB,Smid,Sbot,mF,mU,tA2] at w o
   obtain⟨a,z⟩:=w;obtain⟨_,M,_⟩:=o;exact M a ((z a).mpr rfl)
 refine(cU.symm.trans (kA Finset.card Y)).trans ?_;rw[cJ3 ba,cJ3 bb,Finset.card_biUnion fun a _ b _
  h=>D2 fun H m1 m2=>h (((F1 m2).2 a).mp (((F1 m1).2 a).mpr rfl)),Finset.card_biUnion fun j _ k _
  h=>D2 fun H m1 m2=>h (cM.1 ((F1 m1).2.2.symm.trans (F1 m2).2.2))]
 simp only[Fin.sum_univ_three,Fin.sum_univ_six,U,V,W,aa,ab,ac,ad,an,b0];norm_num
private lemma bR {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))}
 (a : zL (zH d) P) (c : zH d = uV) :
 ∑ B∈P,#B=p:=by
 have h:=Finset.card_biUnion a.2.1;rw[a.2.2,c,cU,kF] at h;exact h.symm
private lemma bH {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))}
 (a : zL (zH d) P) (e : zH d = uV)
 (h : #P = p) :P=uV.image fun i:Fin p=>({i} : FS (Fin p)):=by
 have c:∀ B∈P,#B=1:=fun B hB=>by
  by_contra r;have q:2≤#B:=by have:=(a.1 B hB).card_pos;omega
  have hr:p-1≤∑ C∈P.erase B,#C:=by
   have:=cM2 (P.erase B) Finset.card 1 fun C hC =>(a.1 C (oM hC)).card_pos
   rw[cD hB,h,qM,xO] at this;exact this
  have o:=aQ P Finset.card hB;rw[bR a e] at o;omega
 ext B;refine⟨fun hB=>by obtain⟨i,rfl⟩:=yO3 (c B hB);simp,fun hB => ?_⟩
 obtain⟨i,_,rfl⟩:=I1 hB;obtain⟨C,hC,l⟩:=yB (by rw[a.2.2,e];exact mU i)
 obtain⟨j,rfl⟩:=yO3 (c C hC);rwa [S1 l]
private lemma cW {p} {d : Fin p → ℕ} {P : FS (FS (Fin p))}
 (a : zL (zH d) P) (c : zH d = uV)
 (e : #P = 1) :P={uV}:=by
 obtain⟨B,rfl⟩:=yO3 e
 have:=a.2.2;rw[Finset.singleton_biUnion,id_eq,c] at this;rw[this]
private lemma bu {p} {d : Fin p → ℕ} (hp : 1 ≤ p) {P : FS (FS (Fin p))}
 (a : zL (zH d) P) (e : zH d = uV) :
 1≤#P∧#P ≤ p:=by
 have c:=bR a e
 refine⟨by by_contra h;rw[card_eq_zero.mp (show #P=0 by omega),Finset.sum_empty] at c;omega,?_⟩
 have:=cM2 P Finset.card 1 fun B hB=>(a.1 B hB).card_pos
 rw[qM,xO,c] at this;exact this
private lemma fD : ∃ g:MG (zA ![2,2]) CC, g.1∈UG (zA ![2,2]) CC∧g.1.det=1 ∧ ¬ ∃(z:CC)
 (U:MX (zB ![2,2] uV) (zB ![2,2] uV) CC), ‖z‖=1∧U∈zQ ![2,2]
 uV∧U.det=1 ∧g.1=z•of fun x y=>U (fun i=>x i.1) (fun i=>y i.1):=by
 let o:Fin 2→ℕ := ![2,2];let mk (a b:Fin 2):zA o :=
  fun i=>⟨if i=0 then a.1 else b.1,by fin_cases i<;>simp[o]<;>omega⟩
 have A {a b c e:Fin 2} : mk a b=mk c e↔a=c∧b=e :=⟨fun q=>⟨fX (by
  simpa[mk] using kA Fin.val (cF q 0)),fX (by
  simpa[mk] using kA Fin.val (cF q 1))⟩,fun⟨r,h2⟩=>r▸h2▸rfl⟩
 let f:zA o→CC:=fun x =>if x=mk 0 0 then I else if x=mk 0 1 then -I else 1
 let l:zA o≃zB o uV :=
  ⟨fun x i=>x i.1,fun u i=>u ⟨i,mU i⟩,fun _=>rfl,fun _=>rfl⟩
 have D:diagonal f∈UG (zA o) CC :=J2 (by
   rw[sT,cD2,dG,←Matrix.diagonal_one];exact kA diagonal (funext fun x=>by
    simp only[pI2,f];split_ifs<;>simp))
 have Y:(diagonal f).det=1:=by
  rw[dD,←mQ _ _ (mU (mk 0 0)), ←mQ _ _ (wE ⟨by simp[A],mU (mk 0 1)⟩),pO fun x K=>by
    simp[f,nM K,nM (oM K)]]
  simp[f,A]
 refine⟨ay D,D,Y,fun⟨z,U,_,⟨_,W⟩,_,hge⟩ => ?_⟩
 have C x y:z*U (l x) (l y)=diagonal f x y:=by simpa[ay,l] using (cF (cF hge x) y).symm
 have Z:z≠0:=fun h=>iZ (by simpa[h,f] using (C (mk 0 0) (mk 0 0)).symm)
 have E:∀ a b,zP o uV (l a) (l b)≠0 → f a*f b=z*z :=fun a b V=>rX V (by
   have J:∀ w x,w≠l x→U w (l x)=0:=fun w x h=>(yM ((C (l.symm w) x).trans (dN2 _ fun q=>h (by
    simp[←q])))).resolve_left Z
   have r:=kA (fun X=>z*z*X (l a) (l b)) W
   simp only[mP3,tA] at r;rw[sG (l b) (fun w _ h=>by rw[J w b h,xZ2]) (by simp),
    sG (l a) (fun w _ h=>by rw[J w a h,zX]) (by simp)] at r
   have F:=C a a;have G:=C b b;simp only[dE] at F G
   rw[←F,←G,show z*U (l a) (l a)*(z*U (l b) (l b)) *zP o uV (l a) (l b) =
    z*z*(U (l a) (l a)*zP o uV (l a) (l b)*U (l b) (l b)) by ring,r])
 have H (u v:zA o) (h0:(u 0).1=0∧(v 0).1=1) (r:((u 1).1=0∧(v 1).1=1)∨((u 1).1=1∧(v 1).1=0))
  :zP o uV (l u) (l v)≠0 :=
  pN3 fun⟨i,_⟩ _=>by
   fin_cases i
   · simp[l,h0.1,h0.2]
   · rcases r with ⟨p,q⟩|⟨p,q⟩<;>simp[l,p,q]
 have eq:=(E (mk 0 0) (mk 1 1) (H _ _ ⟨rfl,rfl⟩ (oL ⟨rfl,rfl⟩))).trans
  (E (mk 0 1) (mk 1 0) (H _ _ ⟨rfl,rfl⟩ (oR ⟨rfl,rfl⟩))).symm
 have M:f (mk 0 0)=I:=iP rfl;have P:f (mk 1 1)=1:=by simp[f,A]
 have N:f (mk 0 1) = -I:=(by simp[f,A]);have O:f (mk 1 0)=1:=by simp[f,A]
 rw[M,P,N,O,xO,xO] at eq;have hi:=kA Complex.im eq;norm_num at hi
private lemma fF : {g:MG (zA ![2,2]) CC |
  ∃(z:CC) (U:MX (zB ![2,2] uV) (zB ![2,2] uV) CC),‖z‖=1∧U∈zQ ![2,2]
   uV∧U.det=1 ∧g.1=z•of fun x y=>U (fun i=>x i.1) (fun i=>y i.1)} =
 (zF ![2,2]:Set _):=by
 let a:Fin 2→ℕ := ![2,2]
 have l i:1≤a i:=by fin_cases i<;>simp[a]
 have e:zH a=uV:=fE2 fun i=>by fin_cases i<;>simp[zH,a]
 have G:zL (zH a) {uV}:=⟨by simp,by simp,by simp[e]⟩
 have F:∀ B:({uV} : FS (FS (Fin 2))),
  (fun _=>true) B=true→∀ i∈B.1,a i=2:=fun _ _ i _=>by fin_cases i<;>rfl
 let H:=a4 (d:=a) {uV} (fun _=>true)
 obtain⟨Z,Y⟩:=dC l G _ F;have o:∀ B:({uV} : FS (FS (Fin 2))),B=⟨uV,by simp⟩ :=fun⟨_,r⟩=>sX (S1 r)
 have A : {g:MG (zA a) CC | ∃(z:CC) (U:MX (zB a uV) (zB a uV)
  CC),‖z‖=1∧U∈zQ a uV∧U.det=1 ∧
   g.1=z•of fun x y=>U (fun i=>x i.1) (fun i=>y i.1)}=(H:Set _):=by
  rw[bA l G _ F];have K:zS a uV true ={U | U∈zQ a uV∧U.det=1} :=
   Set.ext fun _=>by simp[zS,show ¬Odd (2:ℕ) from fun⟨_,h⟩=>by omega]
  have N(M:(B:({uV} : FS (FS (Fin 2)))) → MX (zB a B.1) (zB a B.1) CC):yP {uV} M =of fun
   x y=>M ⟨uV,by simp⟩ (fun i=>x i.1) (fun i=>y i.1):=xE fun _ _=>prod_eq_single
    (⟨uV,mG _⟩:({uV} : FS (FS (Fin 2))))
    (fun B _ h=>(h (o B)).elim) fun h=>(h (mU _)).elim
  exact Set.ext fun g =>
   ⟨fun⟨z,U,w,a2,aa,P⟩=>⟨z,fun B=>kA Subtype.val (o B)▸U,w,
    fun B=>by rw[o B,K];exact⟨a2,aa⟩,by rwa [N]⟩,
    fun⟨z,M,w,hM,P⟩=>let V:=K▸hM ⟨uV,mG _⟩
     ⟨z,_,w,V.1,V.2,by rwa [N] at P⟩⟩
 obtain⟨mp,E,_⟩ :=(connected_overgroup_classification (by omega) l).2.1 H Y Z.isConnected
 have D:mp.3=∅:=eM3 fun B r=>by have:=(mp.5 B r).1;have:=cL B;simp at this;omega
 have a1:#mp.1≠1:=fun ab=>by
  have J:=cW mp.2 e ab;obtain⟨g,an,ad,W⟩:=fD;let c:zA a≃zB a uV :=
   ⟨fun x i=>x i.1,fun u i=>u ⟨i,mU i⟩,fun _=>rfl,fun _=>rfl⟩
  have ac:g∈(H:Set _):=by
   rw[E,aW l mp];have q:∀ B:mp.1,B.1=uV:=fun B=>S1 (J▸B.2)
   refine⟨1,fun B=>q B▸reindex c c g.1,norm_one,fun⟨B,X⟩ => ?_,xE fun _ _=>by
     simp only[oS,zE]
     rw[prod_eq_single ⟨univ,by simp[J]⟩ (fun C _ h=>(h (sX (q C))).elim) (by simp)];rfl⟩
   cases q ⟨B,X⟩;change reindex c c g.1∈zS a uV (decide (_∈mp.3))
   simp only[D,nE2,decide_false,zS];refine⟨J2 (xE fun u v => ?_),by rw[dR,ad]⟩
   have O:=cF (cF (J1 an) (c.symm u)) (c.symm v);simp only[sT,mP3,cT,rA,bA2,mA2] at O ⊢
   exact(c.symm.sum_comp fun k=>star (g.1 k (c.symm u))*g.1 k (c.symm v)).trans
    (O.trans (by simp[c.symm.injective.eq_iff]))
  exact W ((Set.ext_iff.mp A g).mpr ac)
 obtain⟨_,_⟩:=bu (p:=2) (by omega) mp.2 e
 rw[A,E,show mp=aq a from mX2 ((bH mp.2 e (by
  omega)).trans (by simp[aq,e])) D, ←cw (by omega) l]
/-- Complete bipartite overgroup classification. -/
theorem bipartite_classification (d : Fin 2 → ℕ) (hd2 : ∀ i : Fin 2, 2 ≤ d i) :
    (∀ G, IsCompactOvergroup d G → IsSwapGeneratedOvergroup d G) ∧
    Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) |
        IsCompactOvergroup d G ∧
          IsConnected (G : Set (GeneralLinearGroup (TensorIdx d) ℂ))} = 2 ∧
    Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) |
        IsCompactOvergroup d G} = (if d 0 = d 1 then 3 else 2) ∧
    ({g : GeneralLinearGroup (TensorIdx ![2, 2]) ℂ |
        ∃ (z : ℂ) (U : Matrix (BlockIdx ![2, 2] Finset.univ)
            (BlockIdx ![2, 2] Finset.univ) ℂ),
          ‖z‖ = 1 ∧ U ∈ blockBilinearUnitarySet ![2, 2] Finset.univ ∧ U.det = 1 ∧
          g.1 = z • Matrix.of fun x y => U (fun i => x i.1) (fun i => y i.1)} =
      (localUnitaryGroup ![2, 2] :
        Set (GeneralLinearGroup (TensorIdx ![2, 2]) ℂ))) := by
 have J:1<=2:=(by omega);have V:∀ i,1<=d i:=fun i=>le_trans (by omega) (hd2 i)
 have w:zH d=uV:=fE2 fun i=>by simp[zH,hd2 i]
 have Y : #(zJ d)<=2:=by simpa using cL (zJ d)
 have M(mp:zN d):mp.3=∅:=eM3 fun B hB=>by
   have h1:=(mp.5 B hB).1;have h2 : #B<=2:=(by simpa using cL B);omega
 have O(mp:zN d):mp.evenBilBlocks=∅:=by simp[MarkedPartition.evenBilBlocks,M mp]
 have a2:∀ G,zG d G->iW d G :=
  (every_overgroup_swapGenerated_iff J V).mpr ⟨Y,fun P hP=>by
   have W:=(bu J hP w).2;refine⟨fun _=>le_trans (Finset.card_filter_le _ _) W,fun m1 m2 g1 g2 => ?_⟩
   by_contra b2
   have:=(cJ3 (disjoint_filter.mpr fun B _ (e1:zC d B=m1) (e2:zC d B=m2)=>b2
    (e1.symm.trans e2))).symm.trans_le
    ((cK2 (union_subset (fB _ P) (fB _ P))).trans W)
   omega⟩
 have a1:Nat.card {G:SG (MG (zA d) CC) | zG d G /\
   IC (G:Set (MG (zA d) CC))}=2:=by
  obtain⟨_,aB,hb,_,_,_⟩:=connected_overgroup_count_and_egf J V;rw[aB,hb.mpr Y,w];simp[qX,rG]
 have ac:Nat.card {G:SG (MG (zA d) CC) | zG d G}=if d 0=d 1 then 3 else 2:=by
  rw[(compact_overgroup_classification J V).2.2.2.2];let A:zN d :=
   ⟨{uV},⟨by simp,by simp,by simp[w]⟩,∅,by simp,by simp⟩
  let v:zN d:=aq d;have ad:A≠v:=fun h=>by
   have:=kA (fun m:zN d=>m.blocks.card) h
   have aA:v.blocks.card=2:=by simp only[v,aq,w];rw[cJ2 _ sJ2];simp
   simp[A,aA] at this
  have aa:(uV:FS (zN d))={A,v}:=fE2 fun mp=>by
   simp only[mU,mN,mS,true_iff];obtain⟨l,u⟩:=bu J mp.2 w
   rcases(by omega:#mp.1=1\/#mp.1=2) with c|c
   · exact oL (mX2 (cW mp.2 w c) (M mp))
   · exact oR (mX2 ((bH mp.2 w c).trans (by simp[v,aq,w])) (M mp))
  have an:card (SG (qC A))=1:=by
   rw[bG A (O A)];have ba:SS (BA A):=⟨fun a b=>sX (eX fun⟨x,Z⟩ =>
    sX ((S1 (a.1 ⟨x,Z⟩).2).trans (S1 (b.1 ⟨x,Z⟩).2).symm))⟩
   convert b8 (BA A) ba
  change ∑ mp∈(uV:FS (zN d)),_=_;rw[aa,sum_pair ad,an]
  have N:v.blocks=uV.image fun i:Fin 2=>({i} : FS (Fin 2)):=by simp[v,aq,w]
  let E:v.blocks:=⟨{0},by simp[N]⟩;let F:v.blocks:=⟨{1},by simp[N]⟩;have ab:E≠F:=fun h=>by
   have:(0:Fin 2)∈({1} : FS (Fin 2)):=by
    rw[<-show ({0} : FS (Fin 2))={1} from kA Subtype.val h];simp
   simp at this
  have K:∀ C:v.blocks,C=E\/C=F:=fun⟨C,hC⟩=>by
   obtain⟨i,_,rfl⟩:=I1 (N▸hC);fin_cases i;exacts[oL rfl,oR rfl]
  by_cases H:d 0=d 1
  · rw[iP H,cE v (O v) rfl ab (by simp[E,F,zC,H]) (fun C c0 c1=>fE ((K C).elim c0 c1))]
  · rw[iN H,bG v (O v),b8 (qA v) ⟨fun⟨q,hσ⟩ ⟨r,hτ⟩ =>
     sX (eX fun C=>by
      have X:∀ o∈BA v,o C=C:=fun o hρ=>by
       have D:=(hρ C).1
       rcases K C with rfl|rfl<;>rcases K (o _) with e|e
       · exact e
       · rw[e] at D;simp only[E,F,zC,prod_singleton] at D;exact xJ D.symm H
       · rw[e] at D;simp only[E,F,zC,prod_singleton] at D;exact xJ D H
       · exact e
      exact(X q hσ).trans (X r hτ).symm)⟩]
 exact⟨a2,a1,ac,fF⟩
/-- Three-qubit diagonal operator `Z ⊗ Z ⊗ Z`. -/
noncomputable def pauliZ3 : Matrix (TensorIdx ![2, 2, 2]) (TensorIdx ![2, 2, 2]) ℂ :=
  tensorProd fun _ => Matrix.diagonal fun a => if a.1 = 0 then (1 : ℂ) else -1
private lemma fH {d : Fin 3 → ℕ} (y : ∀ i, d i = d 0) (H : 2 ≤ d 0)
 (w : zH d = uV) (mp : zN d) :
 card (SG (qC mp))=if #mp.1=3 then 6 else 1:=by
 have J:mp.evenBilBlocks=∅:=eM3 fun B hB=>by
  obtain⟨u,r,hr⟩:=F1 hB;have h1:=(mp.5 B u).1;have h2 : #B≤3:=(by simpa using cL B);omega
 rw[bG mp (J)];by_cases v:#mp.1=3
 · have l:=bH mp.2 w v;have u:mp.3=∅:=eM3 fun B hB=>by
    obtain⟨i,_,rfl⟩:=I1 (l▸mp.4 hB)
    have:=(mp.5 _ hB).1;simp at this
   rw[iP v,em mp l u (fun i j=>(y i).trans (y j).symm),en]
 · rw[iN v];refine b8 (BA mp) ⟨fun⟨c,hσ⟩ ⟨e,hτ⟩=>sX ?_⟩
   obtain⟨hl,hu⟩:=bu (p:=3) (by omega) mp.2 w
   rcases(by omega:#mp.1=1∨#mp.1=2) with M|N
   · have:SS mp.1:=Fintype.card_le_one_iff_subsingleton.mp (by simp[M])
     exact eX fun _=>Subsingleton.elim _ _
   · obtain⟨B1,B2,K,l⟩:=yT2 N;have O:=bR mp.2 w;rw[l,sum_pair K] at O
     have p1:=(mp.2.1 B1 (by simp[l])).card_pos
     have p2:=(mp.2.1 B2 (by simp[l])).card_pos
     have z(C:FS (Fin 3)):zC d C=d 0 ^ #C:=by simp[zC,pC rfl fun i (_:i∈C)=>y i]
     have E:∀ a∈BA mp,∀ C:mp.1,a C=C:=fun a hρ C=>by
      have D:=(hρ C).1;rw[z,z] at D;have A:=pJ H D;have F:C.1∈({B1,B2} : FS _):=l▸C.2
      have G:(a C).1∈({B1,B2} : FS _):=l▸(a C).2;simp only[mN,mS] at F G
      rcases F with o|o<;>rcases G with q|q
      exacts[sX (q.trans o.symm),by rw[o,q] at A;omega,by rw[o,q] at A;omega,sX (q.trans o.symm)]
     exact eX fun C=>(E c hσ C).trans (E e hτ C).symm
private lemma b9 :qY 0=1∧qY 1=1 ∧
 qY 2=2∧qY 3=6∧qY 4=20:=by
 have a:qY 0=1:=by simp[qY]
 have c:qY 1=1:=by simp[qY,a]
 have e:qY 2=2:=by simp[qY,rG,a,c]
 have h:qY 3=6:=by simp[qY,rG,a,c,e,choose]
 have i:qY 4=20:=(by simp[qY,rG,a,c,e,h,choose]);exact⟨a,c,e,h,i⟩
private lemma es :qZ 0 3=5:=by
 have a:qZ 0 0=1:=by simp[qZ,qY]
 have c:qZ 0 1=1:=by simp[qZ,a]
 have e:qZ 0 2=2:=by simp[qZ,rG,a,c]
 simp[qZ,rG,a,c,e,choose]
private lemma fI {d : Fin 3 → ℕ} (c : ∀ i, d i = d 0) (e : 2 ≤ d 0) :
 card (zN d)=if d 0=2 then 6 else 5:=by
 rw[(connected_overgroup_count_and_egf (p:=3) (d:=d) (by omega) (fun i=>by rw[c i];omega)).1]
 by_cases a:d 0=2
 · rw[iP a,show zJ d=uV from fE2 fun i=>by simp[zJ,c i,a],
    show zK d=∅ from fE2 fun i=>by simp[zK,c i,a]]
   simp only[cU,kF,Finset.card_empty,qZ];exact b9.2.2.2.1
 · rw[iN a,show zJ d=∅ from fE2 fun i=>by simp[zJ,c i,a],
    show zK d=uV from fE2 fun i=>by simp[zK,c i];omega]
   simp only[cU,kF,Finset.card_empty];exact es
private lemma et {d : Fin 3 → ℕ} (o : ∀ i, d i = d 0) (u : 2 ≤ d 0) : ∑ mp:zN d,card
 (SG (qC mp)) = if d 0=2 then 11 else 10:=by
 have l:zH d=uV:=fE2 fun i=>by simp[zH,o i];omega
 have v:=fH o u l;let e:zN d:=aq d;have y:e.blocks.card=3:=by
  simp only[e,aq,l];rw[cJ2 _ sJ2];simp
 have w:∀ mp:zN d,#mp.1=3→mp=e:=fun mp z=>by
  have r:=bH mp.2 l z;exact mX2 (r.trans (by simp[e,aq,l])) (eM3 fun B hB=>by
    obtain⟨i,_,rfl⟩:=I1 (r▸mp.4 hB)
    have:=(mp.5 _ hB).1;simp at this)
 have A {c:Type} [FT c] [DE c] (a:c) (f:c→ℕ) (ha6:f a=6) (h1:∀ x,x≠a → f x=1) :
  ∑ x:c,f x=6+(card c-1):=by
  rw[←aQ _ _ (mU a),ha6,sC rfl fun x q=>h1 x (nM q),sK3,cD (mU a),cU];simp
 rw[A e _ ((v e).trans (iP y)) fun x q=>(v x).trans (iN fun h=>q (w x h)),fI o u]
 split_ifs<;>rfl
/-- Tripartite classification and 3-qubit disproof. -/
theorem tripartite_classification :
    (∀ d : Fin 3 → ℕ, (∀ i, 2 ≤ d i) →
      ((∀ G, IsCompactOvergroup d G → IsPartitionPermOvergroup d G) ↔ d ≠ ![2, 2, 2]) ∧
      ((∀ G, IsCompactOvergroup d G → IsSwapGeneratedOvergroup d G) ↔
        ¬ (d 0 = d 1 ∧ d 1 = d 2))) ∧
    (Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx ![2, 2, 2]) ℂ) |
        IsCompactOvergroup ![2, 2, 2] G ∧
          IsConnected (G : Set (GeneralLinearGroup (TensorIdx ![2, 2, 2]) ℂ))} = 6 ∧
     Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx ![2, 2, 2]) ℂ) |
        IsCompactOvergroup ![2, 2, 2] G} = 11 ∧
     ∃ G_sp : Subgroup (GeneralLinearGroup (TensorIdx ![2, 2, 2]) ℂ),
       IsCompactOvergroup ![2, 2, 2] G_sp ∧
       IsPathConnected (G_sp : Set (GeneralLinearGroup (TensorIdx ![2, 2, 2]) ℂ)) ∧
       ¬ IsPartitionPermOvergroup ![2, 2, 2] G_sp ∧
       Module.finrank ℝ (Submodule.span ℝ
         (matrixLieAlg (TensorIdx ![2, 2, 2]) (glMatrixSet G_sp))) = 37 ∧
       G_sp = Subgroup.topologicalClosure (localUnitaryGroup ![2, 2, 2] ⊔
         Subgroup.closure {g | ∃ t : ℝ,
           g.1 = NormedSpace.exp ((t : ℂ) • (Complex.I • pauliZ3))})) ∧
    (∀ m : ℕ, 3 ≤ m →
      Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx ![m, m, m]) ℂ) |
          IsCompactOvergroup ![m, m, m] G ∧
            IsConnected (G : Set (GeneralLinearGroup (TensorIdx ![m, m, m]) ℂ))} = 5 ∧
      Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx ![m, m, m]) ℂ) |
          IsCompactOvergroup ![m, m, m] G} = 10 ∧
      (∀ G, IsCompactOvergroup ![m, m, m] G → IsPartitionPermOvergroup ![m, m, m] G) ∧
      ∃ G, IsCompactOvergroup ![m, m, m] G ∧ ¬ IsSwapGeneratedOvergroup ![m, m, m] G) := by
 have A:1<=3:=(by omega);refine⟨fun d d0 => ?_,?_,fun m hm => ?_⟩
 · have hd i:1<=d i:=le_trans (by omega) (d0 i)
   have ha:zH d=uV:=fE2 fun i=>by simp[zH,d0 i]
   have W : #(zJ d)<=2↔d ≠ ![2,2,2] :=⟨fun h e=>by
     have h3 : #(zJ d)=3:=by
      rw[show zJ d=univ from fE2 fun i=>by
       fin_cases i<;>simp[zJ,cF e _]];simp
     omega,
     fun h=>by
      by_contra hg;have N : #(zJ d)<=3:=by simpa using cL (zJ d)
      have X:=Finset.eq_univ_of_card (zJ d) (by rw[kF];omega)
      exact h (funext fun i=>by
       have:=(F1 (X▸mU i)).2;fin_cases i<;>exact this)⟩
   refine⟨(every_overgroup_partitionPerm_iff A hd).1.trans W,(every_overgroup_swapGenerated_iff A
    hd).trans ⟨fun⟨_,f2⟩ ⟨e1,e2⟩ => ?_,fun hn => ?_⟩⟩
   · let mp:=aq d;have hc:#mp.1=3:=by
      simp only[mp,aq,ha];rw[cJ2 _ sJ2];simp
     have N:=(f2 mp.1 mp.2).1 (d 0);rw[Finset.filter_true_of_mem fun B hB=>by
      obtain⟨i,_,rfl⟩:=I1 hB;fin_cases i<;>simp[zC,e1,e2],hc] at N
     omega
   · refine⟨W.mpr fun e=>hn (by subst e;simp),fun P hP => ?_⟩
     have hc:=(bu A hP ha).2;refine⟨fun m => ?_,fun m1 m2 g1 g2 => ?_⟩
     · by_contra hg
       have hf:=Finset.card_filter_le P (fun B=>zC d B=m)
       have eB:P.filter (fun B=>zC d B=m)=P :=qS2 (fB _ P) (by omega)
       have ek:=bH hP ha (by omega);have be:∀ i:Fin 3,d i=m:=fun i=>by
        have:({i} : FS (Fin 3))∈P.filter (fun B=>zC d B=m):=by rw[eB,ek];exact iG _ (mU i)
        simpa[zC] using (F1 this).2
       exact hn ⟨(be 0).trans (be 1).symm,(be 1).trans (be 2).symm⟩
     · by_contra Z
       let P1:=P.filter fun B=>zC d B=m1
       let P2:=P.filter fun B=>zC d B=m2
       have er:DJ P1 P2:=disjoint_filter.mpr fun _ _ e1 e2=>Z (e1.symm.trans e2)
       have f8:=cJ3 er;have N : #(P1∪P2)<=3 :=(cK2 (union_subset (fB _ P) (fB _ P))).trans hc
       change 2<=#P1 at g1;change 2<=#P2 at g2;omega
 · let o:Fin 3->ℕ := ![2,2,2]
   have E i:1<=o i:=by fin_cases i<;>simp[o]
   have f3:zJ o=uV:=fE2 fun i=>by fin_cases i<;>simp[zJ,o]
   have f4:zK o=∅:=fE2 fun i=>by fin_cases i<;>simp[zK,o]
   have b2:zH o=uV:=fE2 fun i=>by fin_cases i<;>simp[zH,o]
   let F:zN o :=
    ⟨{uV},⟨by simp,by simp,by simp[b2]⟩,{uV},by simp,
     fun B hB=>by rw[S1 hB];exact⟨by simp,fun i _=>by fin_cases i<;>rfl⟩⟩
   let G_sp:=qQ F
   obtain⟨bt,f1,_,c7,c6⟩:=(connected_overgroup_classification A E).1 F
   have cj : ¬ iP2 o G_sp:=fun h=>by
    obtain⟨f7,hb,he⟩:=(bO A E G_sp).mp h;have h0:qS ⟨F,⊥⟩=G_sp:=sL (by
     ext g;simp[((compact_overgroup_classification A E).1 ⟨F,⊥⟩).2.2.1,(normalizer_split_exact E
      F).1];rfl)
    exact Finset.singleton_ne_empty _
     ((kA Sigma.fst ((compact_overgroup_classification A E).2.1 (h0.trans he)))▸hb)
   have eg:zC o uV=8:=by simp[zC,Fin.prod_univ_three,o]
   have eb:finrank RR (span RR (xC _ (gM G_sp)))=37:=by
    rw[c7,Submodule.span_coe_eq_restrictScalars,Submodule.restrictScalars_self,c6]
    have f0:Odd (3:ℕ):=⟨1,rfl⟩;norm_num[F,zT,eg,f0]
   refine⟨by
    rw[(connected_overgroup_count_and_egf A E).2.1,f3,f4]
    simpa[qZ] using b9.2.2.2.1,
    by rw[(compact_overgroup_classification A E).2.2.2.2,
     et (fun i=>by fin_cases i<;>rfl) (by simp[o])];rfl,
    G_sp,bt,f1,cj,eb,?_⟩
   let T1:Set (MG (zA o) CC) :=
    {g | ∃ t:RR,g.1=exp ((t:CC)•(I•pauliZ3))}
   let K:=Subgroup.topologicalClosure (zF o⊔Subgroup.closure T1)
   let w:zA o->CC:=fun x =>∏ i:Fin 3,(if (x i).1=0 then (1:CC) else -1)
   have a2:pauliZ3=diagonal w:=xE fun x y=>by
    by_cases h:x=y
    · subst h;simp[pauliZ3,zD,w]
    · obtain⟨i,hi⟩:=V1 h;rw[dN2 _ h];dsimp only[pauliZ3,zD];exact pY
       (f:=fun j:Fin 3=>diagonal (fun a:Fin (o j)=>if a.1=0 then (1:CC) else -1) (x j) (y j))
       (mU i) (dN2 _ hi)
   have aa(t:RR):exp ((t:CC)•(I•pauliZ3)) =diagonal fun x=>Complex.exp ((t:CC)*I*w x):=by
    have ep:((t:CC)•(I•pauliZ3)) =diagonal fun x=>(t:CC)*I*w x:=by
     rw[a2];ext x y;by_cases h:x=y<;>simp[h,aX]
    rw[ep,xD];ext x y;by_cases h:x=y
    · subst h;simp only[dE,cX2]
      exact map_exp (Pi.evalRingHom (fun _:zA o=>CC) x) (cY x) (fun y=>(t:CC)*I*w y)
    · simp[h,diagonal_apply_ne]
   have O(t:RR):exp ((t:CC)•(I•pauliZ3)) ∈UG (zA o) CC:=by
    refine a3 ?_
    rw[a2];ext x y;by_cases h:x=y
    · subst h;have c6:star (w x)=w x:=by
       simp only[w,star_prod];exact pC rfl fun i _=>by split_ifs<;>simp
      simp[conjTranspose_apply,c6]
    · simp[conjTranspose_apply,diagonal_apply_ne,h,nY h]
   have b0:T1⊆G_sp:=by
    rintro g ⟨t,U⟩;let UB:MX (zB o uV) (zB o uV) CC :=
     diagonal fun u=>Complex.exp ((t:CC)*I*w fun i=>u ⟨i,mU i⟩)
    have c3:UB∈UG _ CC:=J2 (by
     simp only[UB,sT,cD2,dG];refine(kA diagonal (funext fun u => ?_)).trans Matrix.diagonal_one
     have hr:((t:CC)*I*w fun i=>u ⟨i,mU i⟩) =
      ((t*∏ i:Fin 3,(if (u ⟨i,mU i⟩).1=0 then (1:RR) else -1):RR):CC)*I:=by
      simp only[w,ofReal_mul,Complex.ofReal_prod]
      have:∀ i:Fin 3,((if (u ⟨i,mU i⟩).1=0 then (1:RR) else -1:RR):CC) =
       if (u ⟨i,mU i⟩).1=0 then 1 else -1:=fun i=>by split_ifs<;>simp
      simp_rw[this];ring
     rw[pI2,rD,hr,jK,<-ofReal_pow,nI,one_pow,ofReal_one])
    have c2:UBᵀ*zP o uV*UB=zP o uV:=by
     ext u v
     have ev:UBᵀ=UB:=by ext a b;by_cases h:a=b<;>simp[UB,h,eq_comm]
     rw[ev];simp only[UB,Matrix.diagonal_mul,Matrix.mul_diagonal];by_cases hJ:zP o uV u
      v=0;· simp[hJ]
     have c5:w (fun i=>v ⟨i,mU i⟩) = -w (fun i=>u ⟨i,mU i⟩):=by
      have Y(i:Fin 3):(if (v ⟨i,mU i⟩).1=0 then (1:CC) else -1) =-(if (u ⟨i,mU i⟩).1=0 then 1 else
       -1):=by
       have Z:(if (u ⟨i,_⟩).1=0/\(v ⟨i,_⟩).1=1 then (1:CC) else if (u ⟨i,_⟩).1=1/\(v ⟨i,_⟩).1=0 then
        -1 else 0)≠0 :=fun hz=>hJ (pY (mU ⟨i,mU i⟩) hz)
       have f9:(u ⟨i,mU i⟩).1<2:=by have h:=(u ⟨i,mU i⟩).2;fin_cases i<;>exact h
       have fb:(v ⟨i,mU i⟩).1<2:=by have h:=(v ⟨i,mU i⟩).2;fin_cases i<;>exact h
       rcases(by
        omega:(u ⟨i,mU i⟩).1=0\/(u ⟨i,mU i⟩).1=1) with X|X <;> rcases(by
        omega:(v ⟨i,mU i⟩).1=0\/(v ⟨i,mU i⟩).1=1) with hv|hv <;> simp[X,hv] at Z ⊢
      simp only[w,Fin.prod_univ_three,Y];ring
     rw[xC2 _ (zP o univ u v),aX,<-eP,c5]
     have:(t:CC)*I*w (fun i=>u ⟨i,mU i⟩) +(t:CC)*I * -w (fun i=>u ⟨i,mU i⟩)=0:=by ring
     rw[this,cX0,xO]
    refine sC4 ⟨1,fun B=>(S1 B.2).symm▸UB,norm_one,fun⟨B,hB⟩ => ?_,?_⟩
    · cases S1 hB;simp only[F,zS,mS,decide_true,↓reduceIte,
       show Odd (uV:FS (Fin 3)).card from ⟨1,by simp⟩]
      exact⟨c3,c2⟩
    · have f6:(uV:FS F.blocks)={⟨uV,mG _⟩} :=
       fE2 fun⟨B,hB⟩=>by cases S1 hB;exact⟨fun _=>mG _,fun _=>mU _⟩
      rw[U,aa t];ext x y;simp only[sA3,oS,zE,f6,prod_singleton,UB,dA]
      have:((fun i:(uV:FS (Fin 3))=>x i.1)=(fun i:(uV:FS (Fin 3))=>y i.1))↔x=y :=
       ⟨fun h=>funext fun i=>cF h ⟨i,mU i⟩,fun h=>by rw[h]⟩
      simp[this]
   have a1:K<=G_sp:=Subgroup.topologicalClosure_minimal _
    (sup_le bt.2 ((cL3 G_sp).mpr b0)) bt.1.isClosed
   have aA:IK (K:Set _):=bt.1.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) a1
   have aB:PC (zF o:Set (MG (zA o) CC)) :=(cw A E).symm ▸(b3 E (aq o)).1
   have ac:IC (K:Set (MG (zA o) CC)):=by
    let H:=zF o⊔Subgroup.closure T1;let S:Set (MG (zA o) CC):=(H:Set _)
    let J:SG (MG (zA o) CC) :=
     ⟨⟨⟨{x | x∈H/\JI S 1 x},fun{x y} hx ⟨hy,q,W⟩=>⟨H.mul_mem hx.1 hy,hx.2.trans ⟨⟨⟨fun s=>x*q
      s,cK.mul q.continuous⟩,(kA (x * ·) q.source).trans (xO x),kA (x * ·) q.target⟩,fun
      s=>H.mul_mem hx.1 (W s)⟩⟩⟩,⟨H.one_mem,JoinedIn.refl H.one_mem⟩⟩,fun{x} ⟨hx,q,W⟩=>⟨H.inv_mem
      hx,JoinedIn.symm ⟨⟨⟨fun s=>x⁻¹*q s,cK.mul q.continuous⟩,(kA (x⁻¹ * ·) q.source).trans (xO
      x⁻¹),(kA (x⁻¹ * ·) q.target).trans (vC x)⟩,fun s=>H.mul_mem (H.inv_mem hx) (W s)⟩⟩⟩
    have ab:CN fun t:RR=>exp ((t:CC)•(I•pauliZ3)) :=xK.comp (rC.smul cK)
    have hγc:CN (fun t:RR=>ay (O t)) :=Units.continuous_iff.mpr ⟨ab,continuous_star.comp ab⟩
    have cA:zF o<=H:=lS;have cB:Subgroup.closure T1<=H:=le_sup_right
    have N:H<=J:=sup_le (fun x hx=>⟨cA hx,(aB.joinedIn 1 (one_mem _) x hx).mono cA⟩)
     ((cL3 J).mpr fun g ⟨t,U⟩ =>
      ⟨cB (sC4 ⟨t,U⟩),⟨⟨⟨fun s:unitInterval=>ay (O ((s:RR)*t)),hγc.comp (cV.mul cK)⟩,uX (by
       simp[ay]),uX (by simpa[ay] using U.symm)⟩,fun s=>cB (sC4 ⟨(s:RR)*t,rfl⟩)⟩⟩)
    exact(IsPathConnected.isConnected ⟨1,H.one_mem,fun g hg=>(N hg).2⟩).closure
   obtain⟨mp,ad,_⟩:=(connected_overgroup_classification A E).2.1 K
    ⟨aA,le_trans (lS:zF o<=zF o⊔Subgroup.closure T1) (lR2 _)⟩ ac
   change G_sp=K;refine lT ?_ a1
   suffices mp=F by rw[ad,this]
   have d1:ay (O (pi/4))∈qQ mp :=ad▸lR2 _
     ((le_sup_right:Subgroup.closure T1<=zF o⊔Subgroup.closure T1) (sC4 ⟨pi/4,rfl⟩))
   rw[<-sK2,aW E mp] at d1;obtain⟨z,M,_,_,U⟩:=d1;have c1:mp.1={uV}:=by
    obtain⟨l,u⟩:=bu A mp.2 b2;by_cases h1:#mp.1=1;· exact cW mp.2 b2 h1
    exfalso;obtain⟨B,hB⟩:=yC2 (by omega:0<#mp.1);obtain⟨j,d4⟩:=mp.2.1 B hB
    have Z:B≠uV:=fun e=>by
     obtain⟨C,V⟩:=eN3 (by omega:1<#mp.1) B;obtain⟨k,hk⟩:=mp.2.1 C V.1
     exact D1 (mp.2.2.1 V.1 hB V.2) hk (e▸mU k)
    obtain⟨k,hk⟩:∃ k:Fin 3,k∉B:=by
     by_contra Y;exact Z (Finset.eq_univ_iff_forall.mpr fun k =>
      bK fun h=>Y ⟨k,h⟩)
    let mk (a b:Fin 2):zA o:=fun i =>
     ⟨if i=j then a.1 else if i=k then b.1 else 0,by
      have:o i=2:=by fin_cases i<;>rfl
      rw[this];split_ifs;exacts[a.2,b.2,by omega]⟩
    have bb:j≠k:=fun e=>hk (e▸d4)
    have eA a b:(ay (O (pi/4))).1 (mk a b) (mk a b) =z*∏ C:mp.1,M C (fun i=>mk a b i.1) (fun
     i=>mk a b i.1):=by simpa[zE] using cF (cF U (mk a b)) (mk a b)
    have c0:(ay (O (pi/4))).1 (mk 0 0) (mk 0 0) *(ay (O (pi/4))).1 (mk 1 1) (mk 1 1) =(ay (O
     (pi/4))).1 (mk 0 1) (mk 0 1) *
      (ay (O (pi/4))).1 (mk 1 0) (mk 1 0):=by
     simp only[eA,show ∀ p q r s:CC,(z*p)*(z*q)=(z*r)*(z*s) ↔
      z*z*(p*q)=z*z*(r*s) from fun _ _ _ _=>by constructor<;>intro h<;>linear_combination h]
     congr 1;rw[<-pM,<-pM];refine pC rfl fun C _ => ?_
     by_cases V:C.1=B
     · have dw (i:C.1):i.1≠k:=fun e=>hk (e▸V▸i.2)
       rw[show (fun i:C.1=>mk 0 1 i.1)=(fun i:C.1=>mk 0 0 i.1) from funext fun i=>fX (by
        simp[mk,dw i]),
        show (fun i:C.1=>mk 1 0 i.1)=(fun i:C.1=>mk 1 1 i.1) from funext fun i=>fX (by
         simp[mk,dw i])]
     · have d2 (i:C.1):i.1≠j:=fun e =>
        D1 (mp.2.2.1 C.2 hB V) (e▸i.2) d4
       rw[show (fun i:C.1=>mk 1 0 i.1)=(fun i:C.1=>mk 0 0 i.1) from funext fun i=>fX (by
        simp[mk,d2 i]),
        show (fun i:C.1=>mk 0 1 i.1)=(fun i:C.1=>mk 1 1 i.1) from funext fun i=>fX (by
         simp[mk,d2 i]),xC2]
    have eC a b:w (mk a b)=(if a.1=0 then 1 else -1)*(if b.1=0 then 1 else -1):=by
      obtain⟨r,cm,an⟩:∃ r:Fin 3,r≠j/\r≠k:=by
       obtain⟨r,_,hr⟩:=xM2 (s:=({j,k} : FS (Fin 3))) (t:=uV) (by rw[cR bb];simp)
       exact⟨r,by simpa using hr⟩
      have X:(uV:FS (Fin 3))={j,k,r} :=(qS2 (subset_univ _) (by
       rw[bc bb cm.symm an.symm];simp)).symm
      change ∏ i∈uV,_=_;rw[X,Finset.prod_insert (by
       simp[bb,cm.symm]),Finset.prod_insert (by simp[an.symm]),prod_singleton]
      simp only[mk,↓reduceIte,iN bb.symm,iN cm,iN an,xO]
    simp only[ay,aa,dE,<-eP,eC] at c0;have ea:(1:ℕ)≠0:=by omega
    simp only[Fin.val_zero,Fin.val_one,ea,↓reduceIte] at c0
    rw[show ((pi/4:RR):CC)*I*(1*1) +((pi/4:RR):CC)*I*(-1 * -1) =((pi/2:RR):CC)*I by push_cast;ring,
     show ((pi/4:RR):CC)*I*(1 * -1) +((pi/4:RR):CC)*I*(-1*1) =((-(pi/2):RR):CC)*I by push_cast;ring,
     exp_mul_I,exp_mul_I] at c0
    have:=kA Complex.im c0;simp at this;linarith
   have c4:mp.3={uV}:=by
    have b1:=mp.4;rw[c1,Finset.subset_singleton_iff] at b1;rcases b1 with he|he
    · exfalso;have N:=((connected_overgroup_classification A E).2.2 mp F).mp (ad▸a1)
      have cf:({0,1} : FS (Fin 3))∈xN mp:=by simp[xN,b2,c1,he]
      have eU:({0,1} : FS (Fin 3))⊆zH o/\Odd 2:=by
       simpa[xN,F] using N cf
      rcases eU.2 with ⟨_,ht⟩;omega
    · exact he
   exact mX2 c1 c4
 · let D:Fin 3->ℕ := ![m,m,m]
   have ba i:1<=D i:=by fin_cases i<;>simp[D]<;>omega
   have e0:zJ D=∅:=fE2 fun i=>by fin_cases i<;>simp[zJ,D]<;>omega
   have f5:zK D=uV:=fE2 fun i=>by fin_cases i<;>simp[zK,D,hm]
   refine⟨by
    rw[(connected_overgroup_count_and_egf A ba).2.1,e0,f5];simpa[qZ] using es,
    by rw[(compact_overgroup_classification A ba).2.2.2.2,
     et (fun i=>by fin_cases i<;>rfl) (by simp[D];omega),
     iN (show D 0≠2 by simp[D];omega)],
    (every_overgroup_partitionPerm_iff A ba).1.mpr (by simp[e0]),?_⟩
   by_contra Y
   have:=((every_overgroup_swapGenerated_iff A ba).mp fun G hG =>
    bK fun h=>Y ⟨G,hG,h⟩).2
   let mp:=aq D
   have ef:zH D=uV:=fE2 fun i=>by fin_cases i<;>simp[zH,D]<;>omega
   have N:=(this mp.1 mp.2).1 m;rw[Finset.filter_true_of_mem fun B hB=>by
    obtain⟨i,_,rfl⟩:=I1 hB;fin_cases i<;>simp[zC,D]] at N
   have hc:#mp.1=3:=by simp only[mp,aq,ef];rw[cJ2 _ sJ2];simp
   omega
private lemma fK {d : Fin 4 → ℕ} (o : zH d = uV)
 (U : FS (zN d)) (M : ∀ m, m ∈ U)
 [d1 : DecidablePred fun mp : zN d => #mp.1 = 3]
 [d2 : DecidablePred fun mp : zN d =>
  #mp.1 = 2 ∧ ∀ B ∈ mp.1, #B = 2]
 (P : ∀ m : zN d, m.blocks.card = 3 → ∃ A ∈ m.blocks, #A = 2 ∧ ∀ C ∈ m.blocks, C ≠ A →
  #C = 1) :
 (@Finset.filter _ (fun mp:zN d=>#mp.1=3) d1 U).card=6 ∧
 (@Finset.filter _ (fun mp:zN d =>
  #mp.1=2∧∀ B∈mp.1,#B=2) d2 U).card=3:=by
 let c (A:FS (Fin 4)):FS (FS (Fin 4)) :=
  insert A ((uV\A).image fun x=>{x})
 let X (A:FS (Fin 4)) (hA : #A=2):zN d :=
  ⟨c A,⟨fun B hB=>by
   rcases N1 hB with rfl|hB
   · exact yC2 (by omega)
   · obtain⟨_,_,rfl⟩:=I1 hB;simp,
   fun B1 m1 B2 m2 hne=>by
    rcases N1 m1 with rfl|m1<;>rcases N1 m2 with rfl|m2
    · exact(hne rfl).elim
    · obtain⟨_,a,rfl⟩:=I1 m2;exact dR2.mpr (yD2 a).2
    · obtain⟨_,a,rfl⟩:=I1 m1;exact Finset.disjoint_singleton_left.mpr (yD2 a).2
    · obtain⟨_,_,rfl⟩:=I1 m1;obtain⟨_,_,rfl⟩:=I1 m2;exact disjoint_singleton.mpr fun e=>hne (e▸rfl),
   fE2 fun x=>by by_cases a:x∈A<;>simp[c,o,a]⟩,∅,by simp,by simp⟩
 let i (j:Fin 4):FS (FS (Fin 4)):={{0,j},uV\{0,j}};let N (j:Fin 4) (hj:j≠0):zN d :=
  ⟨i j,⟨fun B hB=>by
   rcases N1 hB with rfl|hB;· simp
   rw[S1 hB];exact yC2 (by
    rw[cQ2 (subset_univ _),cR hj.symm];simp),
   fun A m1 B m2 h=>by
    rcases N1 m1 with rfl|m1<;>rcases N1 m2 with rfl|m2
    · exact(h rfl).elim
    · rw[S1 m2];exact disjoint_sdiff_self_right
    · rw[S1 m1];exact disjoint_sdiff_self_left
    · exact(h ((S1 m1).trans (S1 m2).symm)).elim,
   fE2 fun x=>by simp[i,o]⟩,∅,by simp,by simp⟩
 constructor
 · refine(kB (s:=(uV:FS (Fin 4)).powersetCard 2) (fun A hA=>X A (C1 hA).2) (fun A hAm=>by
     have hA:=(C1 hAm).2;refine F2 ⟨M _,?_⟩;change #(c A)=3;rw[cN fun m=>by
      obtain⟨_,_,e⟩:=I1 m;simp[←e] at hA,
      cJ2 _ sJ2,
      cQ2 (subset_univ A),cU,kF,hA])
    (fun A1 m1 A2 _ e=>by
     have q:c A1=c A2:=kA MarkedPartition.blocks e;rcases N1 (show A1∈c A2 by
      rw[←q];exact mH _ _) with rfl | h;· rfl
     obtain⟨_,_,r⟩:=I1 h
     have:=(C1 m1).2;simp[←r] at this)
    (fun mp y=>by
     obtain⟨A,hA,V,v⟩:=P mp (F1 y).2
     refine⟨A,C2 ⟨subset_univ A,V⟩,mX2 (fE2 fun B=>⟨fun hB => ?_,fun hB => ?_⟩) (eM3 fun B hB =>
      ?_).symm⟩
     · rcases N1 hB with rfl|hB;· exact hA
       obtain⟨x,a,rfl⟩:=I1 hB;obtain⟨C,l,J⟩:=yB (by rw[mp.2.2.2,o];exact mU x)
       obtain⟨_,rfl⟩:=yO3 (v C l fun e=>(yD2 a).2 (e▸J))
       rwa [S1 J]
     · by_cases e:B=A;· exact e▸mH _ _
       obtain⟨x,rfl⟩:=yO3 (v B hB e)
       exact mJ2 (I2 ⟨x,wD2 ⟨mU x,D1 (mp.2.2.1 hB hA e) (mG x)⟩,rfl⟩)
     · have:=(mp.5 B hB).1
       by_cases e:B=A;· subst e;omega
       · have:=v B (mp.4 hB) e;omega)).symm.trans ?_
   rw[card_powersetCard,cU,kF];rfl
 · refine(kB (s:=(uV:FS (Fin 4)).erase 0) (fun j hj=>N j (nM hj)) (fun j hj=>by
     have K:=(nM hj).symm;refine F2 ⟨M _,cR fun e=>by
       have:(0:Fin 4)∈uV\{0,j}:=by rw[←e];simp
       simp at this,
      fun B hB=>by
       rcases N1 hB with rfl|hB;· exact cR K
       rw[S1 hB,cQ2 (subset_univ _),cR K];simp⟩)
    (fun z m1 u _ e=>by
     have q:i z=i u:=kA MarkedPartition.blocks e;rcases N1 (show ({0,z} : FS (Fin 4))∈i u by
      rw[←q];exact mH _ _) with r | r
     · have:z∈({0,u} : FS (Fin 4)):=by rw[←r];simp
       simpa[nM m1] using this
     · have:(0:Fin 4)∈uV\{0,u}:=by rw[←S1 r];simp
       simp at this)
    (fun mp y=>by
     obtain⟨_,Y,w⟩:=F1 y;obtain⟨B,hB,O⟩:=yB (by rw[mp.2.2.2,o];exact mU (0:Fin 4))
     have E:(0:Fin 4)∈B:=O;obtain⟨j,hj⟩:=yO3 ((cD E).trans (by rw[w B hB]))
     have H:j≠0:=nM (by rw[hj];simp)
     have F:B={0,j}:=(iE3 E).symm.trans (kA (insert 0) hj)
     obtain⟨C,l⟩:=yO3 (show #(mp.1.erase B)=1 by rw[cD hB,Y])
     have G:C∈mp.1:=oM (by rw[l];simp)
     have W:C=uV\{0,j}:=qS2 (fun x a=>wD2 ⟨mU x,by
       rw[←F];exact D1 (mp.2.2.1 G hB (nM (by rw[l];simp))) a⟩)
      (by rw[w C G,cQ2 (subset_univ _), cR H.symm];simp)
     exact⟨j,wE ⟨H,mU j⟩,mX2 (by change i j=mp.1;rw[←iE3 hB,l,F,W]) (eM3 fun D hD=>by
       have:=(mp.5 D hD).1;have:=w D (mp.4 hD);omega).symm⟩)).symm.trans
    (by simp)
/-- Four-qubit census and orthogonal overgroups. -/
theorem four_qubit_classification :
    let d : Fin 4 → ℕ := fun _ => 2
    Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) |
        IsCompactOvergroup d G ∧
          IsConnected (G : Set (GeneralLinearGroup (TensorIdx d) ℂ))} = 20 ∧
    Nat.card {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ) |
        IsCompactOvergroup d G} = 59 ∧
    ∃ G_so G_o : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ),
      IsCompactOvergroup d G_so ∧
      IsPathConnected (G_so : Set (GeneralLinearGroup (TensorIdx d) ℂ)) ∧
      ¬ IsPartitionPermOvergroup d G_so ∧
      IsCompactOvergroup d G_o ∧
      ¬ IsConnected (G_o : Set (GeneralLinearGroup (TensorIdx d) ℂ)) ∧
      ¬ IsPartitionPermOvergroup d G_o ∧
      glIdentityComponent G_o = (G_so : Set _) ∧
      Module.finrank ℝ (Submodule.span ℝ
        (matrixLieAlg (TensorIdx d) (glMatrixSet G_so))) = 121 ∧
      ∀ i j : Fin 4, i ≠ j →
        permToGL (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl (Fin 2))) ∈ G_so := by
 intro d;have U:1<=4:=(by omega);have P:∀ i:Fin 4,1<=d i:=fun _=>by simp[d]
 have W:zH d=uV:=fE2 fun _=>by simp[zH,d]
 have hq:zJ d=uV:=fE2 fun _=>by simp[zJ,d]
 have hs:zK d=∅:=fE2 fun _=>by simp[zK,d]
 have V(B:FS (Fin 4)):zC d B=2 ^ #B:=by simp[zC,d]
 have ea:Nat.card {G:SG (MG (zA d) CC) | zG d G /\
   IC (G:Set (MG (zA d) CC))}=20:=by
  rw[(connected_overgroup_count_and_egf U P).2.1,hq,hs]
  simpa[qZ] using b9.2.2.2.2
 let J:zN d :=
  ⟨{uV},⟨by simp,by simp,by simp[W]⟩,{uV},by simp,
   fun B hB=>by rw[S1 hB];exact⟨by simp,fun _ _=>rfl⟩⟩
 have aB:card (SG (qC J))=2:=by
  have d0:J.evenBilBlocks={uV}:=fE2 fun B=>by
   simpa only[MarkedPartition.evenBilBlocks,J,mF,mS,and_iff_left_iff_imp] using fun h:B=uV=>h▸(⟨2,by
    simp⟩:Even _)
  have e0:SS (BA J):=⟨fun _ _=>sX (eX fun⟨B,hB⟩=>by
   have:SS J.blocks:=⟨fun⟨x,hx⟩ ⟨y,hy⟩=>sX ((S1 hx).trans (S1 hy).symm)⟩
   exact Subsingleton.elim _ _)⟩
  let c0:qC J:=⟨fun _=>1,1⟩
  refine el c0 (fun h=>nO (cF (kA ComponentGroup.refl h) ⟨uV,by simp[d0]⟩)) fun⟨o,E⟩ => ?_
  cases show E=1 from @Subsingleton.elim _ e0 E 1
  have f4(z:ZMod 2):z=0\/z=1:=by fin_cases z;exacts[oL rfl,oR rfl]
  rcases f4 (o ⟨uV,by simp[d0]⟩) with h0|N
  · left;refine cX (funext fun⟨B,hB⟩ => ?_) rfl
    cases S1 (d0▸hB);exact h0
  · right;refine cX (funext fun⟨B,hB⟩ => ?_) rfl
    cases S1 (d0▸hB);exact N
 have ef:Nat.card {G:SG (MG (zA d) CC) | zG d G}=59:=by
  rw[(compact_overgroup_classification U P).2.2.2.2];have f5:card (zN d)=20:=by
   rw[(connected_overgroup_count_and_egf U P).1,hq,hs]
   simpa[qZ] using b9.2.2.2.2
  have a2:∀ mp:zN d,mp≠J->mp.evenBilBlocks=∅:=fun mp bb =>
   eM3 fun B hB=>by
    obtain⟨ad,r,hr⟩:=F1 hB;have Y:=(mp.5 B ad).1;have h4 : #B<=4:=by simpa using cL B
    have f7:B=uV:=Finset.eq_univ_of_card B (by simp;omega)
    subst f7;have K:mp.1={uV}:=fE2 fun C =>
     ⟨fun Z=>S2 (bK fun h=>by
      obtain⟨x,hx⟩:=mp.2.1 C Z
      exact D1 (mp.2.2.1 Z (mp.4 ad) h) hx (mU x)),
      fun Z=>(S1 Z)▸mp.4 ad⟩
    exact bb (mX2 K (sA2 (show mp.3⊆{uV} from K▸mp.4) (sU3 ad)))
  let M (mp:zN d):Prop :=
   #mp.1=3\/(#mp.1=2/\∀ B∈mp.1,#B=2)
  have f0:∀ m:zN d,m.blocks.card=3 ->
   ∃ A∈m.blocks,#A=2/\∀ C∈m.blocks,C≠A->#C=1:=fun m cm=>by
   have hs:∑ B∈m.blocks,#B=4:=bR m.isPartition W;have hl:∀ B∈m.blocks,#B<=2:=fun B hB=>by
    have:=cM2 (m.blocks.erase B) Finset.card 1 fun C Z =>(m.isPartition.1 C (oM Z)).card_pos
    rw[cD hB,cm,qM,xO] at this;change 2<=∑ x∈m.blocks.erase B,#x at this
    have s0 : #B+∑ x∈m.blocks.erase B,#x=4:=(aQ m.blocks Finset.card hB).trans hs;omega
   obtain⟨A,O,c5⟩:∃ A∈m.blocks,#A=2:=bK fun h=>by
    have Y:∑ B∈m.blocks,#B=3:=(sC rfl (g:=fun _=>1) fun B hB=>by
     have:=(m.isPartition.1 B hB).card_pos;have:=hl B hB
     have : #B≠2:=fun e=>h ⟨B,hB,e⟩;omega).trans (by simp[cm])
    rw[hs] at Y;omega
   refine⟨A,O,c5,fun C Z hCA => ?_⟩
   obtain⟨B1,B2,hn,er⟩:=yT2 (show #(m.blocks.erase A)=2 by rw[cD O,cm])
   have s1:=aQ m.blocks Finset.card O;rw[hs,c5,er,sum_pair hn] at s1
   have p1:=(m.isPartition.1 B1 (oM (by rw[er];simp))).card_pos
   have p2:=(m.isPartition.1 B2 (oM (by rw[er];simp))).card_pos
   rcases N1 (er▸wE ⟨hCA,Z⟩) with rfl|h'
   · omega
   · rw[S1 h'];omega
  have eB(mp:zN d):card (SG (qC mp)) =if mp=J then 2 else if mp=aq d then
   30 else if M mp then 2 else 1:=by
   by_cases N:mp=J;· subst N;simp[aB]
   rw[iN N];by_cases h2:mp=aq d
   · subst h2;rw[iP rfl,bG _ (a2 _ N),em _ (by simp[aq,W]) rfl (fun _ _=>rfl),fC]
   rw[iN h2];have a1:(∀ B∈mp.1,#B<=2)->mp.3=∅:=fun fr =>
    eM3 fun B hB=>by have:=(mp.5 B hB).1;have:=fr B (mp.4 hB);omega
   by_cases Y:M mp
   · rw[iP Y];rcases Y with c3|⟨c2,ab⟩
     · obtain⟨A,O,c5,d2⟩:=f0 mp c3;have ep:∀ B∈mp.1,#B<=2:=fun B hB=>by
        by_cases e:B=A;exacts[e▸c5.le,by have:=d2 B hB e;omega]
       obtain⟨B1,B2,bb,c4⟩:=yT2 (show #(mp.1.erase A)=2 by rw[cD O,c3])
       have m1:=oM (c4▸mH B1 {B2});have m2:=oM (c4▸mJ2 (mG B2))
       have eC : #B1=1:=d2 B1 m1 (nM (by rw[c4];simp))
       have eU : #B2=1:=d2 B2 m2 (nM (by rw[c4];simp))
       refine cE mp (a2 mp N) (a1 ep)
        (show (⟨B1,m1⟩:mp.1)≠⟨B2,m2⟩ from fun e=>bb (kA Subtype.val e))
        (by rw[V,V,eC,eU]) fun C n1 n2 E hσ => ?_
       have hCA:C=⟨A,O⟩:=by
        by_cases h:C.1=A;· exact sX h
        have:C.1∈({B1,B2} : FS _):=c4▸wE ⟨h,C.2⟩
        rcases N1 this with rfl|h'
        · exact xJ (sX rfl) n1
        · exact xJ (sX (S1 h')) n2
       subst hCA;have c7:=(hσ ⟨A,O⟩).1;rw[V,V,c5] at c7;have cA:(E ⟨A,O⟩).1.card=2:=pJ (by omega) c7
       by_cases h:(E ⟨A,O⟩).1=A;· exact sX h
       have:(E ⟨A,O⟩).1∈({B1,B2} : FS _):=c4▸wE ⟨h,(E _).2⟩
       rcases N1 this with e|e
       · rw[e,eC] at cA;omega
       · rw[S1 e,eU] at cA;omega
     · obtain⟨B1,B2,bb,K⟩:=yT2 c2;have m1:B1∈mp.1:=K▸mH _ _;have m2:B2∈mp.1:=K▸mJ2 (mG _)
       exact cE mp (a2 mp N) (a1 fun B hB=>(ab B hB).le)
        (show (⟨B1,m1⟩:mp.1)≠⟨B2,m2⟩ from fun e=>bb (kA Subtype.val e))
        (by rw[V,V,ab B1 m1,ab B2 m2]) fun C n1 n2=>fE (by
         have:C.1∈({B1,B2} : FS _):=K▸C.2
         rcases N1 this with e|e
         · exact n1 (sX e)
         · exact n2 (sX (S1 e)))
   · rw[iN Y,bG mp (a2 mp N)];obtain⟨l,u⟩:=bu U mp.2 W
     refine b8 (BA mp) ⟨fun⟨E,hσ⟩ ⟨F,hτ⟩=>sX ?_⟩
     rcases(by omega:#mp.1=1\/#mp.1=2\/#mp.1=3 \/#mp.1=4) with c
      |
      c | c | c
     · have:SS mp.1:=Fintype.card_le_one_iff_subsingleton.mp (by simp[c])
       exact eX fun _=>Subsingleton.elim _ _
     · obtain⟨B1,B2,bb,K⟩:=yT2 c;have hs:=bR mp.2 W;rw[K,sum_pair bb] at hs
       have p1:=(mp.2.1 B1 (by simp[K])).card_pos
       have p2:=(mp.2.1 B2 (by simp[K])).card_pos
       have f1 : #B1≠#B2:=fun e=>Y (oR ⟨c,fun B hB=>by
        rcases N1 (K▸hB) with rfl|h'
        · omega
        · rw[S1 h'];omega⟩)
       have hf:∀ D∈BA mp,∀ C:mp.1,D C=C:=fun D hρ C=>by
        have c7:=(hρ C).1;rw[V,V] at c7;have cB:=pJ (by omega) c7
        have mC:C.1∈({B1,B2} : FS _):=by simpa only[K] using C.2
        have mR:(D C).1∈({B1,B2} : FS _):=by simpa only[K] using (D C).2
        rcases N1 mC with e1|e1 <;> rcases N1 mR with e2|e2
        · exact sX (e2.trans e1.symm)
        · rw[e1,S1 e2] at cB;exact xJ cB.symm f1
        · rw[S1 e1,e2] at cB;exact xJ cB f1
        · exact sX ((S1 e2).trans (S1 e1).symm)
       exact eX fun C=>(hf E hσ C).trans (hf F hτ C).symm
     · exact xJ (oL c) Y
     · have K:=bH mp.2 W c;exact xJ (mX2 (K.trans (by simp[aq,W])) (a1 fun B hB=>by
         obtain⟨i,_,rfl⟩:=I1 (K▸hB);simp)) h2
  obtain⟨f9,eb⟩:=fK W uV mU f0;have c6 : #(uV.filter M)=9:=by
   have:uV.filter M=(uV.filter fun mp:zN d=>#mp.1=3) ∪(uV.filter fun
    mp:zN d=>#mp.1=2/\∀ B∈mp.1,#B=2) :=
    fE2 fun _=>by simp[M]
   rw[this,cJ3 (disjoint_filter.mpr fun _ _ a b=>by omega),f9,eb]
  have cA:(aq d).blocks.card=4:=by simp only[aq,W];rw[cJ2 _ sJ2];simp
  have fQ:J≠aq d:=fun e=>by have:=kA (fun m:zN d=>m.blocks.card) e;simp[J,cA] at this
  have fz : ¬ M J:=(by simp[M,J]);have fL : ¬ M (aq d):=(by simp[M,cA]);simp_rw[eB]
  have dw(mp:zN d):(if mp=J then 2 else if mp=aq d then 30 else if M mp then 2 else 1)
   =1+(if mp=J then 1 else 0)+(if mp=aq d then 29 else 0) +(if M mp then 1 else 0):=by
   by_cases a:mp=J;· subst a;simp[fQ,fz]
   by_cases b:mp=aq d;· subst b;simp[a,fL]
   by_cases c:M mp<;>simp[a,b,c]
  simp only[dw,sD,Finset.sum_ite,sK3,Finset.filter_eq',mU,↓reduceIte,cS,c6,cU,f5];norm_num
 let G_so:=qQ J;let G_o:=qS ⟨J,⊤⟩
 obtain⟨bt,c1,_,an,b2⟩:=(connected_overgroup_classification U P).1 J
 obtain⟨cj,_,eg,b1,ba⟩:=(compact_overgroup_classification U P).1 ⟨J,⊤⟩
 have d1:finrank RR (span RR (xC _ (gM G_so)))=121:=by
  rw[an,Submodule.span_coe_eq_restrictScalars,Submodule.restrictScalars_self,b2]
  have ev : ¬Odd (4:ℕ):=fun⟨k,hk⟩=>by omega
  simp[J,zT,V,ev]
 have b0:qS ⟨J,⊥⟩=G_so:=sL (by
  ext g;simp[((compact_overgroup_classification U P).1 ⟨J,⊥⟩).2.2.1,(normalizer_split_exact P
   J).1];rfl)
 have cf:∀ H:SG (qC J), ¬ iP2 d (qS ⟨J,H⟩):=fun H h=>by
  obtain⟨fW,hb,he⟩:=(bO U P _).mp h;exact Finset.singleton_ne_empty _
   ((kA Sigma.fst ((compact_overgroup_classification U P).2.1 he))▸hb)
 have aA : ¬ iP2 d G_so:=b0▸cf ⊥;have be : ¬ iP2 d G_o:=cf ⊤
 have ac : ¬ IC (G_o:Set (MG (zA d) CC)):=fun hc=>by
  let c0:qC J:=⟨fun _=>1,1⟩
  have hm:qL J c0∈(qS ⟨J,⊥⟩:Set _):=by
   rw[b0,<-b1];exact hc.isPreconnected.subset_connectedComponentIn G_o.one_mem
    Set.Subset.rfl ((ba c0).mpr trivial)
  exact nO (cF (kA ComponentGroup.refl (gB.mp ((((compact_overgroup_classification U P).1
   ⟨J,⊥⟩).2.2.2.2 c0).mp hm)))
   ⟨uV,by simp[MarkedPartition.evenBilBlocks,J,show Even (4:ℕ) from ⟨2,rfl⟩]⟩)
 refine⟨ea,ef,G_so,G_o,bt,c1,aA,cj,ac,be,b1,d1,fun i j ek => ?_⟩
 let w:eV (zA d):=Equiv.arrowCongr (swap i j) (Equiv.refl (Fin 2))
 have aa (u:zB d uV) :(fun k:(uV:FS (Fin 4))=>u ⟨swap i j (swap i j k.1),mU _⟩)=u :=funext
  fun⟨k,_⟩=>fX (kA (fun q:(uV:FS (Fin 4))=>(u q).1) (sX (swap_apply_self i j k)))
 let πb:eV (zB d uV) :=
  {
   toFun:=fun u k=>u ⟨swap i j k.1,mU _⟩
   invFun:=fun u k=>u ⟨swap i j k.1,mU _⟩
   left_inv:=aa,right_inv:=aa}
 let Ub:MX (zB d uV) (zB d uV) CC :=
  of fun u v=>if u=πb v then 1 else 0
 have dm:Ub∈UG _ CC:=J2 (xE fun u v=>by
  simp only[sT,mP3,cT,Ub,fA,mA2];rw[sG (πb u)];· simp[πb.apply_eq_iff_eq]
  · intro k _ hk;simp[hk]
  · intro h;exact xJ (mU _) h)
 have d3:Ubᵀ*zP d uV*Ub=zP d uV:=by
  ext u v;simp only[mP3,tA,Ub,fA];rw[sG (πb v)]
  · rw[iP rfl,xO,sG (πb u)]
    · rw[iP rfl,oX];simp only[zP];let fj (k:Fin 4):CC :=
       if (u ⟨k,mU k⟩).1=0/\(v ⟨k,mU k⟩).1=1 then 1
       else if (u ⟨k,mU k⟩).1=1/\(v ⟨k,mU k⟩).1=0 then -1 else 0
      exact(Finset.prod_attach uV fun k=>fj (swap i j k)).trans
       ((Equiv.prod_comp (swap i j) fj).trans (Finset.prod_attach uV fj).symm)
    · intro k _ hk;rw[iN hk,zX]
    · intro h;exact xJ (mU _) h
  · intro k _ hk;rw[iN hk,xZ2]
  · intro h;exact xJ (mU _) h
 have d4:Ub.det=1:=by
  let R:={k:Fin 4 // k≠i/\k≠j};have f8:card R=2:=by
   rw[kC ⟨fun k:R=>(⟨k.1,wE ⟨k.2.2,wE ⟨k.2.1,mU _⟩⟩⟩ : ↥((uV.erase i).erase j)),fun k=>⟨k.1,nM (oM
    k.2),nM k.2⟩,fun _=>rfl,fun _=>rfl⟩,card_coe,cD (wE ⟨ek.symm,mU j⟩),cD (mU i)];simp
  let e:zB d uV≃(Fin 2×Fin 2)×(R->Fin 2) :=
   ⟨fun u=>((u ⟨i,mU i⟩,u ⟨j,mU j⟩),fun k=>u ⟨k.1,mU _⟩),fun q k=>if hi:k.1=i then q.1.1 else if
    hj:k.1=j then q.1.2 else q.2 ⟨k.1,hi,hj⟩,
    fun u=>funext fun⟨k,_⟩=>by
     by_cases gi:k=i;· subst gi;simp
     by_cases gj:k=j
     · subst gj;simp[gi]
     · simp[gi,gj],
    fun⟨⟨_,_⟩,_⟩=>pE2 (pE2 (by simp) (by simp[ek.symm])) (funext fun k=>by simp[k.2.1,k.2.2])⟩
  let X:MX (Fin 2×Fin 2) (Fin 2×Fin 2) CC:=of fun p q=>if p=(q.2,q.1) then 1 else 0
  have fR:reindex e e Ub=Matrix.blockDiagonal fun _:R->Fin 2=>X:=by
   ext ⟨p1,r1⟩ ⟨p2,r2⟩;have fb:e (πb (e.symm (p2,r2)))=((p2.2,p2.1),r2):=by
    exact pE2 (pE2 (by simp[e,πb,ek.symm]) (by simp[e,πb])) (funext fun⟨k,f2,f3⟩=>by
      simp[e,πb,wN f2 f3,f2,f3])
   simp only[rA,bA2,Ub,fA,Matrix.blockDiagonal_apply,X,<-e.apply_eq_iff_eq,aS e,fb,Prod.mk.injEq]
   by_cases N:r1=r2<;>by_cases h2:p1=(p2.2,p2.1)<;>simp[N,h2]
  have eA:X.det^2=1:=by
   have fT:X*X=1:=xE fun p q=>by
    simp only[X,mP3,fA,mA2]
    rw[sG (q.2,q.1) (fun _ _ h=>by rw[iN h,xZ2]) (fun h=>(h (mU _)).elim),iP rfl,xO]
   rw[sq,<-dM,fT,dO]
  rw[<-dR e Ub,fR,Matrix.det_blockDiagonal,pR,cU,show card (R->Fin 2)=4 by simp[f8],
   show X.det^4=(X.det^2)^2 by ring,eA,one_pow]
 have f6(B:J.blocks):B.1=uV:=S1 B.2;refine sC4 ⟨1,fun B=>(f6 B).symm▸Ub,norm_one,fun⟨B,hB⟩ => ?_,?_⟩
 · have hb:B=uV:=S1 hB;subst hb;have fO : ¬ Odd (uV:FS (Fin 4)).card:=fun⟨k,hk⟩=>by simp at hk;omega
   simp only[zS,show decide ((univ:FS (Fin 4))∈J.bilBlocks)=true from rfl,↓reduceIte,fO]
   exact⟨⟨dm,d3⟩,d4⟩
 · let B0:J.blocks:=⟨uV,mG _⟩;ext x y;simp only[qH,fA,oS,zE]
   rw[prod_eq_single B0 (fun⟨B,hB⟩ _ hn=>fE (hn (sX (S1 hB)))) (fun hc=>fE (hc (mU B0)))]
   dsimp only[B0];simp only[Ub,fA]
   exact if_congr ⟨fun h=>funext fun k=>by simpa[w,πb] using cF h k.1,
    fun h=>funext fun k=>by simpa[w,πb] using cF h ⟨k,mU k⟩⟩ rfl rfl

end Mathoverflow158540

end
