/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace.
-/
import InitialChartWeak
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportPullback

/-! # Restrict the weak initial current from the regular locus

Use the same test function and the same model measure in a chart of the
resolution open and in its composite with the holomorphic identification.
Only first derivatives of the parameterizations act on the tensors.
-/

open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open private support_pull_eval from RicciFlow.Geometry.Flow.RicciFlow.NativeSupportPullback

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

def regularDiagonal (A : DifferentialForm II V 2) (ψ : E → V) (v z : E) : ℝ :=
  let w := mfderiv II II ψ z v
  A (ψ z) ![w, canonicalRealTangentJ (E := E) (M := V) (ψ z) w]

/-- Weak convergence of the physical metric coefficients in each holomorphic
coordinate parameterization. The open domain, test and direction are independent
of time. Only the given initial potential appears on the right. -/
def RegularWeakCurrent (h : ℝ → SmoothRiemannianMetric II V) (A : DifferentialForm II V 2)
    (u : V → ℝ) : Prop :=
  ∀ (D : Set E) (ψ : E → V), IsOpen D → InjOn ψ D →
    (∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z)) →
    ∀ (v : E) (η : E → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
    Tendsto (fun t => ∫ z, pullbackMetricCoefficients (h t) ψ z v v * η z ∂modelHaar)
      (𝓝[>] 0) (𝓝 ((∫ z, regularDiagonal A ψ v z * η z ∂modelHaar) +
        (∫ z, u (ψ z) * scalarPlane v (Complex.I • v) η z ∂modelHaar) / 2))

private theorem regular_test_eq {D : Set E} {η a b : E → ℝ} (hs : tsupport η ⊆ D)
    (he : ∀ z ∈ D, a z = b z) :
    (∫ z, a z * η z ∂modelHaar) = ∫ z, b z * η z ∂modelHaar := by
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change a z * η z = b z * η z
  by_cases hz : z ∈ D
  · rw [he z hz]
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), mul_zero, mul_zero]

/-- Pull back the current using the metric transport in the incoming theorem.
The background is the actual pullback of A and the potential is u composed with j. -/
theorem initial_regular_pullback (j : M → V) (hj : nativeDiscPointForward E j)
    {h : ℝ → SmoothRiemannianMetric II V} {g : ℝ → SmoothRiemannianMetric II M}
    (ht : nativeDiscPointTransport j h g) {A : DifferentialForm II V 2} {u : V → ℝ}
    (hw : RegularWeakCurrent h A u) :
    InitialWeakCurrent g
      (DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A)
      (u ∘ j) := by
  intro x v η hη hc hs
  let c := chartAt E x
  let ψ := j ∘ c.symm
  have ha := IsManifold.chart_mem_maximalAtlas (I := IC) (n := ∞) x
  have hr := ComplexManifold.maximalAtlas_real ha
  have hd : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  have hinj : Function.Injective j := by
    obtain ⟨D, e, _, he⟩ := hj.2
    exact fun a b hab => e.injective (Subtype.ext ((he a).trans (hab.trans (he b).symm)))
  have hder (a : M) : Function.Injective (mfderiv II II j a) := by
    intro w r he
    by_contra hne
    have hp := (g 0).pos a (w - r) (sub_ne_zero.mpr hne)
    rw [ht 0 a, map_sub, he, sub_self, _root_.map_zero] at hp
    exact lt_irrefl _ hp
  have chain (z : E) (hz : z ∈ c.target) :
      mfderiv II II ψ z =
        (mfderiv II II j (c.symm z)).comp (mfderiv II II c.symm z) :=
    mfderiv_comp z ((SchwarzPotential.contMDiff_real_of_complex hj.1).mdifferentiable
      (by simp) _) (hd.mdifferentiableAt_symm hz)
  have hp : InjOn ψ c.target :=
    fun _ ha _ hb he => c.symm.injOn ha hb (hinj he)
  have hh (z : E) (hz : z ∈ c.target) :
      ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z) := by
    refine ⟨(hj.1 _).comp z (contMDiffAt_symm_of_mem_maximalAtlas ha hz), ?_⟩
    rw [chain z hz]
    exact fun _ _ he => hd.symm.mfderiv_injective hz (hder _ he)
  have hlim := hw c.target ψ c.open_target hp hh v η hη hc hs
  have hA :
      (∫ z, scalarChartDiagonal
        (DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A)
          x v z * η z ∂modelHaar) =
      ∫ z, regularDiagonal A ψ v z * η z ∂modelHaar := by
    apply regular_test_eq hs
    intro z hz
    unfold scalarChartDiagonal regularDiagonal
    dsimp only
    rw [support_pull_eval, canonicalRealTangentJ_mfderiv (hj.1.mdifferentiable (by simp) _),
      chain z hz]
    rfl
  rw [hA]
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  apply regular_test_eq hs
  intro z hz
  rw [initialChartMetric, pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply,
    ht t, chain z hz]
  rfl

/-- Construct the unique transported family before invoking the initial
predicate in the higher-dimensional application. -/
theorem initial_regular_transport [T2Space M] [SigmaCompactSpace M]
    [T2Space V] [SigmaCompactSpace V] (j : M → V) (hj : nativeDiscPointForward E j)
    {h : ℝ → SmoothRiemannianMetric II V} {A : DifferentialForm II V 2} {u : V → ℝ}
    (hw : RegularWeakCurrent h A u) :
    ∃! g, nativeDiscPointTransport j h g ∧
      InitialWeakCurrent g
        (DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj.1) A)
        (u ∘ j) := by
  obtain ⟨g, ht, hu⟩ := native_disc_marking_pointtransport E j hj h
  exact ⟨g, ⟨ht, initial_regular_pullback j hj ht hw⟩, fun _ H => hu _ H.1⟩

end MMPCheck
end
