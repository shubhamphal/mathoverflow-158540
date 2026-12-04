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
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Connected.PathConnected

/-!
# Challenge Definitions and Theorem Statements for MathOverflow 158540

Public definitions and target theorem statements (with `sorry` placeholders) for the complete
classification of compact subgroups `G <= GL(ℂ^{d_1} ⊗ ... ⊗ ℂ^{d_p})` containing the local unitary
group `U(d_1) ⊗ ... ⊗ U(d_p)`, negatively resolving MathOverflow question 158540.
-/

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow158540

open scoped Matrix Finset ComplexOrder
open Matrix (of GeneralLinearGroup unitaryGroup)
open Equiv (Perm swap apply_symm_apply)
open Finset (mem_filter length_sort)
open NormedSpace (exp)

/-- Product index type `∀ j, Fin (d j)`. -/
abbrev TensorIdx {p : ℕ} (d : Fin p → ℕ) : Type :=
  (i : Fin p) → Fin (d i)

/-- Block index type `∀ j : B, Fin (d j)`. -/
abbrev BlockIdx {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) : Type :=
  (i : B) → Fin (d i.1)

/-- Subsystem dimension `∏ j ∈ B, d j`. -/
def blockDim {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) : ℕ :=
  ∏ i ∈ B, d i

def tensorProd {p : ℕ} {d : Fin p → ℕ}
    (A : (i : Fin p) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (TensorIdx d) (TensorIdx d) ℂ :=
  fun x y => ∏ i : Fin p, A i (x i) (y i)

def partTensor {p : ℕ} {d : Fin p → ℕ} (P : Finset (Finset (Fin p)))
    (M : (B : P) → Matrix (BlockIdx d B.1) (BlockIdx d B.1) ℂ) :
    Matrix (TensorIdx d) (TensorIdx d) ℂ :=
  fun x y => ∏ B : P, M B (fun i => x i.1) (fun i => y i.1)

lemma tensorProd_one {p : ℕ} (d : Fin p → ℕ) :
    tensorProd (fun i : Fin p => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) = 1 := by
  sorry

lemma tensorProd_mul {p : ℕ} {d : Fin p → ℕ}
    (A B : (i : Fin p) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun i => A i * B i) := by
  sorry

lemma units_inv_eq_of_left_inv {n : Type*} [Fintype n] [DecidableEq n]
    {g : GeneralLinearGroup n ℂ} {B : Matrix n n ℂ} (h : B * g.1 = 1) :
    g⁻¹.1 = B := by
  sorry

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
    (h1 : m₁.blocks = m₂.blocks) (h2 : m₁.bilBlocks = m₂.bilBlocks) : m₁ = m₂ := by
  cases m₁; cases m₂; cases h1; cases h2; rfl

def MarkedPartition.evenBilBlocks {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Finset (Finset (Fin p)) :=
  mp.bilBlocks.filter fun B => Even B.card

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

def blockReflPerm {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) : Perm (BlockIdx d B) :=
  if h : ∀ i : B, 1 ≤ d i.1 then
    swap (fun i : B => (⟨0, h i⟩ : Fin (d i.1)))
      (fun i : B => (⟨d i.1 - 1, Nat.sub_lt (h i) Nat.one_pos⟩ : Fin (d i.1)))
  else Equiv.refl (BlockIdx d B)

def listDim {p : ℕ} (d : Fin p → ℕ) : List (Fin p) → ℕ
  | [] => 1
  | i :: l => d i * listDim d l

def listTupleEquiv {p : ℕ} (d : Fin p → ℕ) :
    (l : List (Fin p)) → ((k : Fin l.length) → Fin (d (l.get k))) ≃ Fin (listDim d l)
  | [] =>
    { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ k => Fin.elim0 k
      left_inv := fun _ => funext fun k => Fin.elim0 k
      right_inv := fun ⟨_, hr⟩ => Fin.ext (Nat.lt_one_iff.mp hr).symm }
  | i :: l =>
    (Fin.consEquiv (fun k : Fin (i :: l).length => Fin (d ((i :: l).get k)))).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin (d i))) (listTupleEquiv d l)).trans finProdFinEquiv)

lemma listProd_sort_eq_blockDim {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) :
    listDim d (B.sort (· ≤ ·)) = blockDim d B := by
  sorry

lemma sort_get_eq_orderIso {p : ℕ} (B : Finset (Fin p)) (k : Fin (B.sort (· ≤ ·)).length) :
    ((B.orderIsoOfFin rfl) (finCongr (length_sort (· ≤ ·)) k)).1 = (B.sort (· ≤ ·)).get k := by
  sorry

def blockIdxEquivFin {p : ℕ} (d : Fin p → ℕ) (B : Finset (Fin p)) :
    BlockIdx d B ≃ Fin (blockDim d B) :=
  let l := B.sort (· ≤ ·)
  let e : Fin l.length ≃ B :=
    (finCongr (length_sort (· ≤ ·))).trans (B.orderIsoOfFin rfl).toEquiv
  (Equiv.piCongrLeft' (fun i : B => Fin (d i.1)) e.symm).trans
    ((Equiv.piCongrRight fun k : Fin l.length =>
      finCongr (congrArg d (sort_get_eq_orderIso B k))).trans
      ((listTupleEquiv d l).trans (finCongr (listProd_sort_eq_blockDim d B))))

def blockTransport {p : ℕ} (d : Fin p → ℕ) (B₁ B₂ : Finset (Fin p))
    (h : blockDim d B₁ = blockDim d B₂) : BlockIdx d B₁ ≃ BlockIdx d B₂ :=
  (blockIdxEquivFin d B₁).trans ((finCongr h).trans (blockIdxEquivFin d B₂).symm)

lemma blockAut_inv_mem {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d} {σ : Perm mp.blocks}
    (hσ : ∀ B : mp.blocks, blockDim d (σ B).1 = blockDim d B.1 ∧
      ((σ B).1 ∈ mp.bilBlocks ↔ B.1 ∈ mp.bilBlocks))
    (B : mp.blocks) :
    blockDim d (σ⁻¹ B).1 = blockDim d B.1 ∧
      ((σ⁻¹ B).1 ∈ mp.bilBlocks ↔ B.1 ∈ mp.bilBlocks) := by
  sorry

/-- Shape- and mark-preserving block symmetries. -/
def BlockAut {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Subgroup (Equiv.Perm mp.blocks) where
  carrier := {σ | ∀ B : mp.blocks,
    blockDim d (σ B).1 = blockDim d B.1 ∧
    ((σ B).1 ∈ mp.bilBlocks ↔ B.1 ∈ mp.bilBlocks)}
  one_mem' _ := ⟨rfl, Iff.rfl⟩
  mul_mem' hσ hτ B := ⟨(hσ _).1.trans (hτ B).1, (hσ _).2.trans (hτ B).2⟩
  inv_mem' hσ := blockAut_inv_mem hσ

/-- Outer component group of `mp`. -/
structure ComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) where
  refl : mp.evenBilBlocks → ZMod 2
  perm : BlockAut mp

lemma ComponentGroup.ext {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d}
    {a b : ComponentGroup mp} (h₁ : a.refl = b.refl) (h₂ : a.perm = b.perm) : a = b := by
  cases a; cases b; cases h₁; cases h₂; rfl

lemma evenBil_of_blockAut_inv {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d}
    (σ : BlockAut mp) (B : mp.evenBilBlocks) :
    (σ.1⁻¹ ⟨B.1, mp.bil_subset (mem_filter.mp B.2).1⟩).1 ∈ mp.evenBilBlocks := by
  sorry

def blockAutActRefl {p : ℕ} {d : Fin p → ℕ} {mp : MarkedPartition d}
    (σ : BlockAut mp) (η : mp.evenBilBlocks → ZMod 2) : mp.evenBilBlocks → ZMod 2 :=
  fun B => η ⟨(σ.1⁻¹ ⟨B.1, mp.bil_subset (mem_filter.mp B.2).1⟩).1, evenBil_of_blockAut_inv σ B⟩

instance instGroupComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Group (ComponentGroup mp) where
  one := ⟨0, 1⟩
  mul c₁ c₂ := ⟨c₁.refl + blockAutActRefl c₁.perm c₂.refl, c₁.perm * c₂.perm⟩
  inv c := ⟨blockAutActRefl c.perm⁻¹ (-c.refl), c.perm⁻¹⟩
  mul_assoc a b c :=
    ComponentGroup.ext (funext fun _ => add_assoc _ _ _) (mul_assoc a.perm b.perm c.perm)
  one_mul a := ComponentGroup.ext (funext fun _ => zero_add _) (one_mul a.perm)
  mul_one a := ComponentGroup.ext (funext fun _ => add_zero _) (mul_one a.perm)
  inv_mul_cancel a := ComponentGroup.ext (funext fun _ => neg_add_cancel _) (inv_mul_cancel a.perm)

instance instDecidableEqMarkedPartition {p : ℕ} (d : Fin p → ℕ) :
    DecidableEq (MarkedPartition d) :=
  fun a b =>
    if h1 : a.blocks = b.blocks then
      if h2 : a.bilBlocks = b.bilBlocks then isTrue (MarkedPartition.ext h1 h2)
      else isFalse fun h => h2 (congrArg MarkedPartition.bilBlocks h)
    else isFalse fun h => h1 (congrArg MarkedPartition.blocks h)

instance instDecidableIsSetPartition {p : ℕ} (A : Finset (Fin p))
    (P : Finset (Finset (Fin p))) : Decidable (IsSetPartition A P) :=
  inferInstanceAs (Decidable ((∀ B ∈ P, B.Nonempty) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧ P.biUnion id = A))

instance instFintypeMarkedPartition {p : ℕ} (d : Fin p → ℕ) :
    Fintype (MarkedPartition d) :=
  Fintype.ofEquiv {pair : Finset (Finset (Fin p)) × Finset (Finset (Fin p)) //
      IsSetPartition (activeFactors d) pair.1 ∧ pair.2 ⊆ pair.1 ∧
        ∀ B ∈ pair.2, 3 ≤ B.card ∧ ∀ i ∈ B, d i = 2}
    { toFun := fun ⟨⟨P, L⟩, hP, hL, hV⟩ => ⟨P, hP, L, hL, hV⟩
      invFun := fun mp => ⟨(mp.blocks, mp.bilBlocks), mp.isPartition, mp.bil_subset, mp.bil_valid⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

instance instDecidableEqBlockAut {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    DecidableEq (BlockAut mp) :=
  Subtype.instDecidableEq

instance instFintypeBlockAut {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Fintype (BlockAut mp) :=
  Fintype.ofEquiv {σ : Perm mp.blocks // ∀ B : mp.blocks,
    blockDim d (σ B).1 = blockDim d B.1 ∧
      ((σ B).1 ∈ mp.bilBlocks ↔ B.1 ∈ mp.bilBlocks)} (Equiv.refl _)

instance instDecidableEqComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    DecidableEq (ComponentGroup mp) :=
  fun a b =>
    if h1 : a.refl = b.refl then
      if h2 : a.perm = b.perm then isTrue (ComponentGroup.ext h1 h2)
      else isFalse fun h => h2 (congrArg ComponentGroup.perm h)
    else isFalse fun h => h1 (congrArg ComponentGroup.refl h)

instance instFintypeComponentGroup {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Fintype (ComponentGroup mp) :=
  Fintype.ofEquiv ((mp.evenBilBlocks → ZMod 2) × BlockAut mp)
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun c => (c.refl, c.perm)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma pairwiseDisjoint_unique_block {p : ℕ} {P : Finset (Finset (Fin p))}
    (hpd : (P : Set (Finset (Fin p))).PairwiseDisjoint id)
    {i : Fin p} (hex : ∃ B : P, i ∈ B.1) : ∃! B ∈ P, i ∈ B := by
  sorry

def partPermFun {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)} {P : Finset (Finset (Fin p))}
    (hP : IsSetPartition A P) (σ : Perm P)
    (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1)
    (x : TensorIdx d) : TensorIdx d :=
  fun i =>
    if h : ∃ B : P, i ∈ B.1 then
      let hexu := pairwiseDisjoint_unique_block hP.2.1 h
      let hspec := Finset.choose_spec (fun B : Finset (Fin p) => i ∈ B) P hexu
      let B : P := ⟨Finset.choose (fun B : Finset (Fin p) => i ∈ B) P hexu, hspec.1⟩
      let hCB : blockDim d (σ⁻¹ B).1 = blockDim d B.1 :=
        (hdim (σ⁻¹ B)).symm.trans (congrArg (fun D : P => blockDim d D.1) (apply_symm_apply σ B))
      blockTransport d (σ⁻¹ B).1 B.1 hCB (fun j : (σ⁻¹ B).1 => x j.1) ⟨i, hspec.2⟩
    else x i

lemma partPermFun_inv_dim {p : ℕ} {d : Fin p → ℕ} {P : Finset (Finset (Fin p))}
    (σ : Perm P) (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) (B : P) :
    blockDim d (σ⁻¹ B).1 = blockDim d B.1 :=
  (hdim (σ⁻¹ B)).symm.trans (congrArg (fun D : P => blockDim d D.1) (apply_symm_apply σ B))

lemma partPermFun_left_inv {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
    {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P) (σ : Perm P)
    (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) (x : TensorIdx d) :
    partPermFun hP σ⁻¹ (partPermFun_inv_dim σ hdim) (partPermFun hP σ hdim x) = x := by
  sorry

lemma partPermFun_right_inv {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)}
    {P : Finset (Finset (Fin p))} (hP : IsSetPartition A P) (σ : Perm P)
    (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) (x : TensorIdx d) :
    partPermFun hP σ hdim (partPermFun hP σ⁻¹ (partPermFun_inv_dim σ hdim) x) = x := by
  sorry

def partPermEquiv {p : ℕ} {d : Fin p → ℕ} {A : Finset (Fin p)} {P : Finset (Finset (Fin p))}
    (hP : IsSetPartition A P) (σ : Perm P)
    (hdim : ∀ B : P, blockDim d (σ B).1 = blockDim d B.1) : Perm (TensorIdx d) where
  toFun := partPermFun hP σ hdim
  invFun := partPermFun hP σ⁻¹ (partPermFun_inv_dim σ hdim)
  left_inv := partPermFun_left_inv hP σ hdim
  right_inv := partPermFun_right_inv hP σ hdim

lemma permMat_mul {n : Type*} [Fintype n] [DecidableEq n] (π ρ : Perm n) :
    (of fun x y : n => if x = π y then (1 : ℂ) else 0) *
      (of fun x y : n => if x = ρ y then (1 : ℂ) else 0) =
      of fun x y : n => if x = (π * ρ) y then (1 : ℂ) else 0 := by
  sorry

lemma permMat_one {n : Type*} [DecidableEq n] :
    (of fun x y : n => if x = (1 : Perm n) y then (1 : ℂ) else 0) = 1 := by
  sorry

def permToGL {p : ℕ} {d : Fin p → ℕ} (π : Perm (TensorIdx d)) :
    GeneralLinearGroup (TensorIdx d) ℂ where
  val := of fun x y => if x = π y then 1 else 0
  inv := of fun x y => if x = π⁻¹ y then 1 else 0
  val_inv := (permMat_mul π π⁻¹).trans ((mul_inv_cancel π).symm ▸ permMat_one)
  inv_val := (permMat_mul π⁻¹ π).trans ((inv_mul_cancel π).symm ▸ permMat_one)

lemma evenBilBlocks_pairwiseDisjoint {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    (mp.evenBilBlocks : Set (Finset (Fin p))).PairwiseDisjoint id :=
  fun _ hB _ hC hne =>
    mp.isPartition.2.1 (mp.bil_subset (mem_filter.mp hB).1)
      (mp.bil_subset (mem_filter.mp hC).1) hne

def reflPermFun {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d)
    (η : mp.evenBilBlocks → ZMod 2) (x : TensorIdx d) : TensorIdx d :=
  fun i =>
    if h : ∃ B : mp.evenBilBlocks, i ∈ B.1 then
      let hexu := pairwiseDisjoint_unique_block (evenBilBlocks_pairwiseDisjoint mp) h
      let hspec := Finset.choose_spec (fun B : Finset (Fin p) => i ∈ B) mp.evenBilBlocks hexu
      let B : mp.evenBilBlocks :=
        ⟨Finset.choose (fun B : Finset (Fin p) => i ∈ B) mp.evenBilBlocks hexu, hspec.1⟩
      if η B = 0 then x i
      else blockReflPerm d B.1 (fun j : B.1 => x j.1) ⟨i, hspec.2⟩
    else x i

lemma reflPermFun_involutive {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d)
    (η : mp.evenBilBlocks → ZMod 2) : Function.Involutive (reflPermFun mp η) := by
  sorry

def reflPermEquiv {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d)
    (η : mp.evenBilBlocks → ZMod 2) : Perm (TensorIdx d) :=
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

/-- Dimension profile with only swap overgroups. -/
def IsSwapExhaustiveDimProfile {p : ℕ} (d : Fin p → ℕ) (P : Finset (Finset (Fin p))) : Prop :=
  (∀ m : ℕ, (P.filter fun B => blockDim d B = m).card ≤ 2) ∧
    ∀ m₁ m₂ : ℕ,
      2 ≤ (P.filter fun B => blockDim d B = m₁).card →
      2 ≤ (P.filter fun B => blockDim d B = m₂).card →
      m₁ = m₂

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

def matrixLieAlg (n : Type*) [Fintype n] [DecidableEq n] (S : Set (Matrix n n ℂ)) :
    Set (Matrix n n ℂ) :=
  {X | Xᴴ = -X ∧ ∀ t : ℝ, exp ((t : ℂ) • X) ∈ S}

def glMatrixSet {n : Type*} [Fintype n] [DecidableEq n]
    (G : Subgroup (GeneralLinearGroup n ℂ)) : Set (Matrix n n ℂ) :=
  (fun g : GeneralLinearGroup n ℂ => g.1) '' (G : Set (GeneralLinearGroup n ℂ))

def glIdentityComponent {n : Type*} [Fintype n] [DecidableEq n]
    (G : Subgroup (GeneralLinearGroup n ℂ)) : Set (GeneralLinearGroup n ℂ) :=
  connectedComponentIn (G : Set (GeneralLinearGroup n ℂ)) 1

/-- Normalized partial trace on factor `j`. -/
noncomputable def factorTraceProj {p : ℕ} {d : Fin p → ℕ} (j : Fin p)
    (X : Matrix (TensorIdx d) (TensorIdx d) ℂ) : Matrix (TensorIdx d) (TensorIdx d) ℂ :=
  fun x y =>
    if x j = y j then
      ((d j : ℂ)⁻¹) * ∑ a : Fin (d j), X (Function.update x j a) (Function.update y j a)
    else 0

def isotypicSet {p : ℕ} (d : Fin p → ℕ) (S : Finset (Fin p)) :
    Set (Matrix (TensorIdx d) (TensorIdx d) ℂ) :=
  {X | Xᴴ = -X ∧ (∀ j ∈ S, factorTraceProj j X = 0) ∧ (∀ j ∉ S, factorTraceProj j X = X)}

lemma isotypicSet_zero_mem {p : ℕ} (d : Fin p → ℕ) (S : Finset (Fin p)) :
    (0 : Matrix (TensorIdx d) (TensorIdx d) ℂ) ∈ isotypicSet d S := by
  sorry

lemma isotypicSet_add_mem {p : ℕ} {d : Fin p → ℕ} {S : Finset (Fin p)}
    {X Y : Matrix (TensorIdx d) (TensorIdx d) ℂ}
    (hX : X ∈ isotypicSet d S) (hY : Y ∈ isotypicSet d S) : X + Y ∈ isotypicSet d S := by
  sorry

lemma isotypicSet_smul_mem {p : ℕ} {d : Fin p → ℕ} {S : Finset (Fin p)} (r : ℝ)
    {X : Matrix (TensorIdx d) (TensorIdx d) ℂ} (hX : X ∈ isotypicSet d S) :
    r • X ∈ isotypicSet d S := by
  sorry

noncomputable def isotypicSubmodule {p : ℕ} (d : Fin p → ℕ) (S : Finset (Fin p)) :
    Submodule ℝ (Matrix (TensorIdx d) (TensorIdx d) ℂ) where
  carrier := isotypicSet d S
  zero_mem' := isotypicSet_zero_mem d S
  add_mem' := isotypicSet_add_mem
  smul_mem' := isotypicSet_smul_mem

/-- Admissible Pauli supports of `mp`. -/
def markedPartitionFamily {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Finset (Finset (Fin p)) :=
  (activeFactors d).powerset.filter fun S =>
    S = ∅ ∨ ∃ B ∈ mp.blocks, S ⊆ B ∧ (B ∈ mp.bilBlocks → Odd S.card)

/-- Real Lie subalgebra attached to `mp`. -/
noncomputable def markedPartitionLieAlg {p : ℕ} {d : Fin p → ℕ} (mp : MarkedPartition d) :
    Submodule ℝ (Matrix (TensorIdx d) (TensorIdx d) ℂ) :=
  ⨆ S ∈ markedPartitionFamily mp, isotypicSubmodule d S

/-- Three-qubit diagonal operator `Z ⊗ Z ⊗ Z`. -/
noncomputable def pauliZ3 : Matrix (TensorIdx ![2, 2, 2]) (TensorIdx ![2, 2, 2]) ℂ :=
  tensorProd fun _ => Matrix.diagonal fun a => if a.1 = 0 then (1 : ℂ) else -1

/-- Every compact overgroup of `LU(d)` is unitary. -/
theorem automatic_unitarity {p : ℕ} {d : Fin p → ℕ} (hd : ∀ i, 1 ≤ d i)
    {G : Subgroup (GeneralLinearGroup (TensorIdx d) ℂ)}
    (hG : IsCompactOvergroup d G) :
    (∀ g ∈ G, g.1 ∈ unitaryGroup (TensorIdx d) ℂ) ∧
      IsClosed (G : Set (GeneralLinearGroup (TensorIdx d) ℂ)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Criterion for all overgroups swap-generated. -/
theorem every_overgroup_swapGenerated_iff {p : ℕ} {d : Fin p → ℕ} (hp : 1 ≤ p)
    (hd : ∀ i, 1 ≤ d i) :
    (∀ G, IsCompactOvergroup d G → IsSwapGeneratedOvergroup d G) ↔
      (qubitFactors d).card ≤ 2 ∧
        ∀ P, IsSetPartition (activeFactors d) P → IsSwapExhaustiveDimProfile d P := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow158540

end
