import IndexTheory.Index.CompletedDPlus4
import IndexTheory.Index.MetricCotangentH4Real
import IndexTheory.Index.SmoothRealCodifferential4
import IndexTheory.Index.SmoothDPlus4
import Mathlib.Tactic.Linter

/-!
# The smooth H4 Gårding estimate with a vanishing error term

`SmoothH4GardingInput` is the interface between the smooth elliptic estimate (P7) and the literal
transfer to Codex's Coulomb slice `K4` (P8). For the literal geometry — the spin-c cocycle `C` with
coframes `q`, the H3 partition `(ρ, a, b)` of `(complexCore C)`, the metric coframe cover `Q` and the
H4 partition `(σ, a₀, b₀)` of `Q.complexCore` — it says: there are an error functional `Δ` and a
constant `K` with

  ‖α‖_{H4} ≤ K (‖d⁺α‖_{H3} + Δ α + ‖α‖_{H3})

for every smooth real one-form `α`, and `Δ γₙ → 0` along every sequence of smooth forms that is
Cauchy in H4 and whose codifferential tends to zero in L². The binder names and order follow the
literal S02a predicate.
-/
noncomputable section
namespace IndexTheory.Index.S02aSmoothInput
open Bundle Set Filter Topology MeasureTheory DifferentialGeometry MetricComplexCotangent
open DifferentialGeometry.Integral.Measure SmoothRealCodifferential4 SmoothDPlus4
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexTwoForm4
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)

/-- **The smooth H4 Gårding estimate with a vanishing error term**, at one literal geometry. -/
def SmoothH4GardingInput {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricCoframeCover g κ)
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I M univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet) :
    Prop :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  ∃ (Δ : SmoothRealOneForm (I := I) (M := M) → ℝ) (K : ℝ),
    (∀ α : SmoothRealOneForm (I := I) (M := M),
      ‖HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀
          ha₀ hb₀ (Q.fromRealForm α)‖ ≤
        K * (‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b
            ha hb (dPlus C g q hm hq α)‖ + Δ α +
          ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber) I g σ a₀ b₀
            ha₀ hb₀ (Q.fromRealForm α)‖)) ∧
    ∀ γ : ℕ → SmoothRealOneForm (I := I) (M := M),
      CauchySeq (fun n => HermitianSectionH4.smoothEmbeddingH4 (F := C4) (V := Q.complexCore.Fiber)
        I g σ a₀ b₀ ha₀ hb₀ (Q.fromRealForm (γ n))) →
      Tendsto (fun n => smoothDeltaL2 Q (γ n)) atTop (𝓝 0) →
      Tendsto (fun n => Δ (γ n)) atTop (𝓝 0)

end IndexTheory.Index.S02aSmoothInput
#lint- only unusedArguments simpNF checkType synTaut
