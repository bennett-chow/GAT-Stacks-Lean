/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateProduct
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPrefix
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseSquare

/-! # Physical transpose on every prefix with a strong forward trace -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The forward L² endpoint acts on the original long reverse solution.
The test datum at the earlier clock is an actual function. -/
def nativeConjugatePrefixContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (s : ℝ) (hs : s < c) (ht : c - s ≤ T),
      let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
      let L := Lp ℝ 2 (μ c)
      let ha := sub_pos.mpr hs
      ∀ (G : NativeSlabEvolution (c := c) S ha) (P : L →L[ℝ] L),
        nativeForwardEndpointPairing S ha G P →
        ∀ (y : L) (f : M → ℝ) (u : Icc (0 : ℝ) (c - s) → L) (U : ℝ → M → ℝ),
          (y : M → ℝ) =ᵐ[μ c] f → Continuous u → u ⟨c - s, ha.le, le_rfl⟩ = P y →
          (∀ t ∈ Ioo s c, U t =ᵐ[μ c] u (projIcc 0 (c - s) ha.le (t - s))) →
          Tendsto (fun t => ∫ x, (U t x - P y x) ^ 2 ∂μ c) (𝓝[<] c) (𝓝 0) ∧
          ∀ h : L, Integrable (fun x => P y x * h x) (μ c) ∧
            Integrable (fun x => f x * F.scalarL2 h ⟨c - s, ha.le, ht⟩ x) (μ s) ∧
            (∫ x, P y x * h x ∂μ c) =
              ∫ x, f x * F.scalarL2 h ⟨c - s, ha.le, ht⟩ x ∂μ s


/-- A continuous family of L² classes has its terminal square trace
on any family of representatives on the open interval. -/
private lemma prefix_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s c : ℝ} (hs : s < c) (u : Icc (0 : ℝ) (c - s) → Lp ℝ 2 μ) (U : ℝ → X → ℝ)
    (z : Lp ℝ 2 μ) (hu : Continuous u)
    (hz : u ⟨c - s, sub_nonneg.mpr hs.le, le_rfl⟩ = z)
    (hU : ∀ t ∈ Ioo s c, U t =ᵐ[μ] u (projIcc 0 (c - s) (sub_nonneg.mpr hs.le) (t - s))) :
    Tendsto (fun t => ∫ x, (U t x - z x) ^ 2 ∂μ) (𝓝[<] c) (𝓝 0) := by
  let v := fun t => u (projIcc 0 (c - s) (sub_nonneg.mpr hs.le) (t - s))
  have hv : Continuous v := hu.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
  have he : v c = z := by
    unfold v
    rw [projIcc_of_mem _ (show c - s ∈ Icc (0 : ℝ) (c - s) from
      ⟨sub_nonneg.mpr hs.le, le_rfl⟩)]
    exact hz
  have ht : Tendsto (fun t => ‖v t - z‖ ^ 2) (𝓝[<] c) (𝓝 0) := by
    have h : Continuous (fun t => ‖v t - z‖ ^ 2) := (hv.sub continuous_const).norm.pow 2
    simpa only [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (h.tendsto c).mono_left (nhdsWithin_le_nhds (s := Iio c))
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht'
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (v t) z, hU t ht'] with x hx hy
  change U t x = v t x at hy
  rw [hx, Pi.sub_apply, hy, Real.inner_apply, sq]

/-- Prefix uniqueness identifies the earlier physical slice independently
of the chosen shorter evolution. Only the reference null sets move. -/
theorem native_conjugate_prefix {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeConjugatePrefixContract S := by
  intro hS c T hT hr F s hs ht μ L ha G P hP y f u U hy hu hz hU
  refine ⟨prefix_square hs u U (P y) hu hz hU, ?_⟩
  intro h
  have he := ((native_scalar_prefix S hS c T hT hr F _ ha ht).2 G h).1
    ⟨c - s, ha.le, le_rfl⟩
  have hp := hP y h
  rw [he, sub_sub_cancel] at hp
  have hac : μ s ≪ μ c := by
    unfold μ
    rw [riemannianVolumeMeasure_eq_withDensity (S.family.metric c) (S.family.metric s)]
    exact withDensity_absolutelyContinuous _ _
  have eq : (fun x => y x * F.scalarL2 h ⟨c - s, ha.le, ht⟩ x) =ᵐ[μ s]
      fun x => f x * F.scalarL2 h ⟨c - s, ha.le, ht⟩ x := by
    have hy' : (y : M → ℝ) =ᵐ[μ s] f := hac.ae_le hy
    filter_upwards [hy'] with x hx
    rw [hx]
  exact ⟨hp.1, hp.2.1.congr eq, hp.2.2.trans (integral_congr_ae eq)⟩

end DifferentialGeometry.PDE.RicciFlow
end
