import IndexTheory.Index.S03ProductsInput
import IndexTheory.Index.S03ProductsAbstract
import IndexTheory.Index.S03ProductsKernel
import IndexTheory.Index.S03Pi3Global
import Mathlib.Tactic.Linter

/-!
# S03 products: the tame Π3 on Codex's completed objects (the SW quadratic)

The literal SW quadratic is `q(ψ) = B ψ ψ` with `B = QuadraticCompletedRange4.polarizationH3Closed`,
the unique bounded symmetric completion `H4⁺ →L[ℝ] H4⁺ →L[ℝ] R` (where `R` is the closed
imaginary-self-dual H3 range) of the smooth polarization. This file
* **identifies `B` on smooth data:** `quadraticPolarization_smooth`,
  `↑(B (e4 s) (e4 t)) = e3 (polarized s t)`;
* **transfers Π3 by density** to all completed H4 spinors:
  - `exists_completed_polarized_tame_bound` (from the named input `PolarizedH3TameBound`):
    `‖B u v‖ ≤ c ((sup u + ‖u‖₂) ‖v‖₃ + ‖u‖₃ (sup v + ‖v‖₂))`;
  - **(a)** `exists_completed_quadratic_tame_bound` (no hypothesis; it uses
    `S03Pi3Global.polarizedH3TameBound_holds`):
    `‖B s s‖ ≤ c ((sup s + ‖s‖₂) ‖s‖₃ + ‖s‖₃ (sup s + ‖s‖₂))`.

Conventions:
- `sup s = S03Sup.supH4 s`;
- `‖s‖₂ = ‖toH2 (toH4.toH3 s)‖`, `‖s‖₃ = ‖HermitianSectionH4.toH3 s‖`;
- `‖B u v‖` is the norm of the closed range `R` (equal to the C6 H3 norm of `↑(B u v)`).

Theorems carry their geometry as explicit binders. Cross-carrier steps are closed by `kclose`
(kernel-checked), as in `S03ProductsClifford`.
-/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace IndexTheory.Index.S03Products
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open HermitianSectionL2 MetricComplexTwoForm4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
set_option hygiene false
local notation "P2" => HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P3" => HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "Z3" => HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
local notation "R3" => ↥(HermitianSectionH3ClosedRange.allChartRange (F := C6)
  (V := (complexCore C).Fiber) I g ρ a b ha hb MetricTwoFormRange4.imaginarySelfDual)
local notation "e4p" => HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "t3p" => HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "t2p" => HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "pol" => QuadraticCompletedRange4.polarizationH3Closed g q hm hq ρ a b ha hb
local notation "supP" => S03Sup.supH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
set_option hygiene true

section Family
variable {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
  [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
  [iSC : SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [iJ : Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
attribute [local instance] worldMeasurableSpace worldBorelSpace

/-- **The literal SW polarization** `B = QuadraticCompletedRange4.polarizationH3Closed`, valued in
the C6 H3 (`↑(B u v)`), transported into the shared S03 world. The literal quadratic is
`q(ψ) = B ψ ψ`, and `‖B u v‖ = ‖quadraticPolarization u v‖`. -/
def quadraticPolarization : P4 → P4 → Z3 := by
  kexact fun u v => Subtype.val (pol u v)

end Family

section Bounds
attribute [local instance] worldMeasurableSpace worldBorelSpace

/-- **Identification of the literal polarization on smooth data:**
`↑(B (e4 s) (e4 t)) = e3 (polarized s t)` (Codex's `QuadraticSmoothSection4.polarized`). -/
theorem quadraticPolarization_smooth {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) (s t : PositiveSmoothL2 C g) :
    quadraticPolarization C g q hm hq ρ a b ha hb (e4p s) (e4p t) =
      HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
        (QuadraticSmoothSection4.polarized C g q hm hq s t) := by
  kclose (QuadraticCompletedRange4.polarizationH3Closed_spec g q hm hq ρ a b ha hb).1 s t

/-- **Π3 on completed objects** (from the named input): for all completed H4 spinors `u`, `v`,
`‖B u v‖ ≤ c ((sup u + ‖u‖₂) ‖v‖₃ + ‖u‖₃ (sup v + ‖v‖₂))`. -/
theorem exists_completed_polarized_tame_bound {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (hP : PolarizedH3TameBound C g q hm hq ρ a b ha hb) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : P4,
      ‖quadraticPolarization C g q hm hq ρ a b ha hb u v‖ ≤ c * ((supP u + ‖t2p (t3p u)‖) * ‖t3p v‖ +
        ‖t3p u‖ * (supP v + ‖t2p (t3p v)‖)) := by
  obtain ⟨c, hc, hs⟩ := hP
  have hsm : ∀ s t : PositiveSmoothL2 C g,
      ‖quadraticPolarization C g q hm hq ρ a b ha hb (e4p s) (e4p t)‖ ≤ c * ((supP (e4p s) + ‖t2p (t3p (e4p s))‖) * ‖t3p (e4p t)‖ +
        ‖t3p (e4p s)‖ * (supP (e4p t) + ‖t2p (t3p (e4p t))‖)) := by
    intro s t
    kclose kapp% le_of_eqs [kapp% congrArg [fun z : Z3 => ‖z‖,
        (QuadraticCompletedRange4.polarizationH3Closed_spec g q hm hq ρ a b ha hb).1 s t],
      kapp% congrArg₂ [fun S T : ℝ => c * ((S + ‖t2p (t3p (e4p s))‖) * ‖t3p (e4p t)‖ +
          ‖t3p (e4p s)‖ * (T + ‖t2p (t3p (e4p t))‖)),
        S03Sup.supH4_smoothEmbedding I g ρ a b ha hb s,
        S03Sup.supH4_smoothEmbedding I g ρ a b ha hb t],
      hs s t]
  have hL : Continuous fun p : P4 × P4 => ‖quadraticPolarization C g q hm hq ρ a b ha hb p.1 p.2‖ := by
    kclose kapp% Continuous.comp [@continuous_norm Z3 _, kapp% Continuous.subtype_val
      [kapp% ContinuousLinearMap.continuous₂ [pol]]]
  have hS : Continuous fun u : P4 => supP u := by
    kclose S03Sup.continuous_supH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb
  have h3 : Continuous fun u : P4 => ‖t3p u‖ := by
    kclose kapp% Continuous.comp [@continuous_norm P3 _,
      kapp% ContinuousLinearMap.continuous [t3p]]
  have h2 : Continuous fun u : P4 => ‖t2p (t3p u)‖ := by
    kclose kapp% Continuous.comp [@continuous_norm P2 _, kapp% Continuous.comp
      [kapp% ContinuousLinearMap.continuous [t2p], kapp% ContinuousLinearMap.continuous [t3p]]]
  have hR : Continuous fun p : P4 × P4 => c * ((supP p.1 + ‖t2p (t3p p.1)‖) * ‖t3p p.2‖ +
      ‖t3p p.1‖ * (supP p.2 + ‖t2p (t3p p.2)‖)) :=
    continuous_const.mul ((((hS.comp continuous_fst).add (h2.comp continuous_fst)).mul
      (h3.comp continuous_snd)).add ((h3.comp continuous_fst).mul
        ((hS.comp continuous_snd).add (h2.comp continuous_snd))))
  have he : DenseRange (e4p) :=
    HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb
  refine ⟨c, hc, ?_⟩
  kclose kapp% le_of_denseRange'
    [fun (u : P4) (v : P4) => ‖quadraticPolarization C g q hm hq ρ a b ha hb u v‖,
    fun (u : P4) (v : P4) => c * ((supP u + ‖t2p (t3p u)‖) * ‖t3p v‖ +
        ‖t3p u‖ * (supP v + ‖t2p (t3p v)‖)),
    he, he, hL, hR, hsm]

/-- **(a) The completed tame Π3 at the diagonal** (no hypothesis): for every completed positive H4
spinor `s`, the literal quadratic `B s s` satisfies
`‖B s s‖ ≤ c ((sup s + ‖s‖₂) ‖s‖₃ + ‖s‖₃ (sup s + ‖s‖₂))`. Π3 on smooth sections is
`S03Pi3Global.polarizedH3TameBound_holds`. -/
theorem exists_completed_quadratic_tame_bound {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : P4,
      ‖quadraticPolarization C g q hm hq ρ a b ha hb s s‖ ≤ c * ((supP s + ‖t2p (t3p s)‖) * ‖t3p s‖ +
        ‖t3p s‖ * (supP s + ‖t2p (t3p s)‖)) := by
  have h0 := exists_completed_polarized_tame_bound C g q hm hq ρ a b ha hb
    (S03Pi3Global.polarizedH3TameBound_holds C g q hm hq ρ a b ha hb)
  exact h0.imp fun c hc => ⟨hc.1, fun s => hc.2 s s⟩

end Bounds
end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
