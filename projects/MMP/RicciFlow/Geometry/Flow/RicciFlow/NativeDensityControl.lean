/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalTest
import RicciFlow.Geometry.Flow.RicciFlow.NativeGradientRealization
import RicciFlow.Analysis.Sobolev.CanonicalPhysicalAction

/-! # A single family of physical adjoint densities on a proper row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- Recover physical-time control of the density from the lag equation and unit bound. -/
def nativeDensityControlContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ),
    let g := S.family.metric
    (∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular) →
    (∀ t ∈ D.regular, ∀ x, 0 < k t x) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => k s x)
      (-ΔG (g t) (k t) x + metricScalarAt (g t) x * k t x) t) →
    ∀ W : ℝ → ∀ x : M, TangentSpace I x,
      nativeWeightedAdjointFieldContract (fun r => g (c - r))
        (fun r x => k (c - r) x) c T W →
      (∀ r ∈ Ioo (0 : ℝ) T, ∀ x : M,
        let X := (k (c - r) x)⁻¹ • W r x
        (g (c - r)).inner x X X ≤ 1) →
      nativeExactPairRate g c T W ∧
      ∀ t ∈ Ioo (c - T) c, ∀ x : M,
        let Y := W (c - t) x
        let X := (k t x)⁻¹ • Y
        (g t).inner x X X ≤ 1 ∧ (g t).inner x Y Y ≤ k t x ^ 2

/-- The scalar and geometric inputs for a single compact heat evolution. -/
def nativeCompactHeatTrial {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (s c : ℝ) (h : C^∞⟮I, M; ℝ⟯)
    (u : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  let g := S.family.metric
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let B := fun t y => gradFun (g t) (u t) y
  ∃ K V N M₀ : ℝ, 0 ≤ K ∧ 0 ≤ V ∧ 0 ≤ N ∧ 0 ≤ M₀ ∧
  ∃ U : Set ℝ, IsOpen U ∧ U ⊆ D.regular ∧ Ioc s c ⊆ U ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) ∧
    (∀ t ∈ U, ∀ x, HasDerivAt (fun τ => u τ x) (ΔG (g t) (u t) x) t) ∧
    (∀ t ∈ Ioc s c, (∫ x, k t x ∂μ t) = 1) ∧
    (∀ t ∈ Ioo s c, ∀ x, k t x ^ 2 ≤ M₀) ∧
    (∀ t ∈ Ioo s c, ∀ x, -K ≤ metricScalarAt (g t) x) ∧
    (∀ t ∈ Ioo s c, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) ∧
    (∀ d : ℝ, 0 < d → s + 2 * d < c →
      ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S (s + d) d L) ∧
    (∀ t ∈ Ioo s c, ∀ x, |ΔG (g t) h x| ≤ N) ∧
    (∀ t ∈ Ioo s c, ∀ x, |u t x - h x| ≤ N * (t - s)) ∧
    (∀ t ∈ Ioo s c, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ Icc t c, ∀ x, normGradSqFun (g r) (u r) x ≤ C ^ 2) ∧
    (∀ b ∈ Ioo s c, ∀ t ∈ Ioo s b, slabLogLaplacian S t (b - t) ∧
      slabAction S t (b - t) (fun r => frobeniusSqGradVector (g r) (B r)))

/-- One density family before the source lag, one forward contraction before the source.
These same densities satisfy the action, divergence identity and scalar commutation. -/
def nativeProperCompactRow {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T : ℝ) : Prop :=
  let g := S.family.metric
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let q := g c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∃ w : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    (w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k c x))) ∧
    let P := fun Z : Test => (exists_unique_native_weighted_source_map q Z.val
      Z.property.1 Z.property.2).choose w
    ∃ W : Test → ℝ → ∀ x : M, TangentSpace I x,
      (∀ Z : Test,
        let X := fun t x => (k t x)⁻¹ • W Z (c - t) x
        let en := fun t => ∫ x, k t x * ambientGradientSquare (g t) (X t) x ∂μ t
        let source := ∫ x, k c x * q.inner x (Z.val x) (Z.val x) ∂μ c
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun p : ℝ × M => (⟨p.2, W Z p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) ∧
        nativeWeightedAdjointFieldContract (fun r => g (c - r))
          (fun r x => k (c - r) x) c T (W Z) ∧
        nativeLocalCovectorTrace g k c X Z.val ∧
        ∀ s ∈ Ioo (c - T) c,
          let m := fun x => k s x * (g s).inner x (X s x) (X s x)
          (∀ x, (g s).inner x (X s x) (X s x) ≤ 1) ∧ Integrable m (μ s) ∧
          IntervalIntegrable en volume s c ∧
          (∫ x, m x ∂μ s) + 2 * (∫ r in s..c, en r) ≤ source ∧ source ≤ 1) ∧
      ∀ r ∈ Ioo (0 : ℝ) T,
        let s := c - r
        ∃ F : TensorL2 1 0 (g s) →L[ℝ] TensorL2 1 0 q, ‖F‖ ≤ 1 ∧
        ∃ hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (k s x)),
        ∀ (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h) (u : ℝ → C^∞⟮I, M; ℝ⟯),
          nativeCompactHeatTrial S k s c h u →
          let Y := F (weightedGradientInput (g s) (k s) hs h hh)
          let B := fun x => gradFun q (u c) x
          let e := fun x => k c x * normGradSqFun q (u c) x
          compactVectorRealization q Y (fun x => Real.sqrt (k c x) • B x) ∧
          Integrable e (μ c) ∧ ‖Y‖ ^ 2 = (∫ x, e x ∂μ c) ∧
          (∫ x, e x ∂μ c) ≤ (∫ x, k s x * normGradSqFun (g s) h x ∂μ s) ∧
          ∀ Z : Test, ∃ A : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
            (∀ x, A x = W Z r x) ∧
            let d := rowAdjointDivergence (g s) (k s) A
            let f := fun x => k c x * q.inner x (Z.val x) (B x)
            let a := fun x => k s x * h x * d x
            Integrable f (μ c) ∧ Integrable a (μ s) ∧
            (∫ x, f x ∂μ c) = ⟪P Z, Y⟫_ℝ ∧ ⟪P Z, Y⟫_ℝ = -(∫ x, a x ∂μ s)

omit [SigmaCompactSpace M] in
/-- The density itself is bounded by the original row, without a positive lower constant. -/
theorem native_density_control {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeDensityControlContract S := by
  intro k c T g hreg hp hd W hw hx
  have hlag (t : ℝ) (ht : t ∈ Ioo (c - T) c) : c - t ∈ Ioo (0 : ℝ) T :=
    ⟨sub_pos.mpr ht.2, sub_lt_comm.mp ht.1⟩
  have hr (t : ℝ) (ht : t ∈ Ioo (c - T) c) : t ∈ D.regular := by
    simpa only [sub_sub_cancel] using hreg _ (Ioo_subset_Icc_self (hlag t ht))
  refine ⟨native_exact_pair_rate g k c T (fun t ht => hp t (hr t ht))
    (fun t ht => hd t (hr t ht)) W hw, ?_⟩
  intro t ht x Y X
  have h : (g t).inner x X X ≤ 1 := by
    simpa only [sub_sub_cancel] using hx _ (hlag t ht) x
  have he : k t x • X = Y := smul_inv_smul₀ (hp t (hr t ht) x).ne' Y
  refine ⟨h, ?_⟩
  calc
    (g t).inner x Y Y = (g t).inner x (k t x • X) (k t x • X) := by rw [he]
    _ = k t x ^ 2 * (g t).inner x X X := by
      simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, sq]
    _ ≤ k t x ^ 2 := mul_le_of_le_one_right (sq_nonneg _) h

end DifferentialGeometry.PDE.RicciFlow
end
