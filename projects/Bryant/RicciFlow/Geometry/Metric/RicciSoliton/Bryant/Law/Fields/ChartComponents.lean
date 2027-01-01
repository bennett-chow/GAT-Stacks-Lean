/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ScalarComponents
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletLocalSobolev

/-! # Weak derivatives of bundle components in Euclidean coordinates

The proof uses the local Riemannian-volume restriction operator of the foundation.
Its closedness argument follows the scalar Dirichlet chart proof, applied here to
the scalar components of the weighted covariant first jet on an open manifold.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
local notation "G" => Lp V₄ 2 μ × Lp D₄ 2 μ
local notation "D" => dirichletTestFields (univ : Set M)
local notation "iso" => toEuclidean (E := Euc 4)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The inverse chart in the Euclidean coordinates used by Sobolev functions. -/
def componentChartInverse (p : M) (z : V₄) : M := (extChartAt I₄ p).symm ((iso).symm z)

/-- The open coordinate target for local component testing. -/
def componentChartTarget (p : M) : Set V₄ := iso '' (extChartAt I₄ p).target

omit [SigmaCompactSpace M] [T3Space M] in
theorem componentChart_contDiffOn (p : M) (s : C^∞⟮I₄, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (fun z => s (componentChartInverse p z)) (componentChartTarget p) := by
  apply (scalarOnE_contDiffOn p s.contMDiff).comp (iso).symm.contDiff.contDiffOn
  rintro z ⟨y, hy, rfl⟩
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy

omit [SigmaCompactSpace M] [T3Space M] in
theorem componentChart_partial (p : M) (s : C^∞⟮I₄, M; ℝ⟯)
    {z : V₄} (hz : z ∈ componentChartTarget p) (i : ι) :
    fderiv ℝ (fun y => s (componentChartInverse p y)) z (EuclideanSpace.single i 1) =
      mvfderiv I₄ s (componentChartInverse p z) (chartBasisVecFiber (I := I₄) p i
        (componentChartInverse p z)) := by
  obtain ⟨y, hy, rfl⟩ := hz
  have hx := (extChartAt I₄ p).map_target hy
  have hi : y ∈ interior (extChartAt I₄ p).target := by
    simpa only [(isOpen_extChartAt_target (I := I₄) p).interior_eq] using hy
  change _ = mfderiv I₄ 𝓘(ℝ, ℝ) s _ _
  rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt p
    ((s.contMDiff _).mdifferentiableAt (by simp))]
  · change fderiv ℝ ((scalarOnE (I := I₄) p s) ∘ (iso).symm) _ _ = _
    rw [(iso).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, componentChartInverse,
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I₄ p).right_inv hy]
    exact congrArg _ (chartModelBasis_apply i).symm
  · simpa only [componentChartInverse, ContinuousLinearEquiv.symm_apply_apply,
      extChartAt_source_eq_chartAt_source] using hx
  · simpa only [componentChartInverse, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I₄ p).right_inv hy] using hi

variable (F : MeasurableTangentFrame g) (f : C^∞⟮I₄, M; ℝ⟯)
    (p : M) {Ω : Set V₄} (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hs : closure Ω ⊆ componentChartTarget p)

/-- A compact Sobolev section tested against a smooth compact frame field has
an actual Euclidean weak gradient. The derivative is identified with the two
metric-compatible covariant terms through the common `L²` chart restriction. -/
theorem graph_component_memW1p (Y : D) (X : ι → D)
    (hX : ∀ z ∈ Ω, ∀ i, (X i).val (componentChartInverse p z) =
      chartBasisVecFiber (I := I₄) p i (componentChartInverse p z))
    {U : Set M} {Z : G} (hZ : Z ∈ F.dirichletGraph f U) :
    let R := chartRestrictionLp g p hΩ.measurableSet hK hs 2
    ∃ w : DeGiorgi.MemW1pWitness 2 (R (componentL2 F f Y Z.1)) Ω, ∀ z i,
      w.weakGrad z i = R (scalarDerivativeL2 F f (X i) Y Z) z := by
  let R := chartRestrictionLp g p hΩ.measurableSet hK hs 2
  let V : G →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    R.comp ((componentL2 F f Y).comp (ContinuousLinearMap.fst ℝ _ _))
  let L := fun i => R.comp (scalarDerivativeL2 F f (X i) Y)
  have hweak (i : ι) : DeGiorgi.HasWeakPartialDeriv i (L i Z) (V Z) Ω := by
    obtain ⟨P, hP, ht⟩ := mem_closure_iff_seq_limit.mp hZ
    choose T hT using hP
    have ht' : Tendsto (fun n => F.testGraphMap f U (T n)) atTop (𝓝 Z) := by
      simpa only [MeasurableTangentFrame.testGraphMap_apply, hT] using ht
    let Pn := fun n => F.testGraphMap f U (T n)
    apply hasWeakPartialDeriv_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) i
      (u_n := fun n => V (Pn n)) (g_n := fun n => L i (Pn n))
      (fun n => Lp.memLp _) (fun n => Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    · intro n
      let s := vectorPairing g (T n).val Y.val
      have hw := hasWeakPartialDeriv_of_contDiffOn hΩ
        (((componentChart_contDiffOn p s).mono (subset_closure.trans hs)).of_le (by simp)) i
      have hval : ⇑(V (Pn n)) =ᵐ[volume.restrict Ω] fun z => s (componentChartInverse p z) :=
        (chartRestrictionLp_coeFn g p hΩ.measurableSet hK hs 2 _).trans
          (ae_chartInverse_of_ae g p hΩ.measurableSet hK hs (componentL2_test F f Y (T n)))
      have hder : ⇑(L i (Pn n)) =ᵐ[volume.restrict Ω] fun z =>
          fderiv ℝ (fun y => s (componentChartInverse p y)) z (EuclideanSpace.single i 1) := by
        have h1 := chartRestrictionLp_coeFn g p hΩ.measurableSet hK hs 2
          (scalarDerivativeL2 F f (X i) Y (Pn n))
        have h2 := ae_chartInverse_of_ae g p hΩ.measurableSet hK hs
          (scalarDerivativeL2_test F f (X i) Y (T n))
        filter_upwards [h1, h2, ae_restrict_mem hΩ.measurableSet] with z hz₁ hz₂ hz
        change R (scalarDerivativeL2 F f (X i) Y (Pn n)) z = _
        rw [hz₁, hz₂, componentChart_partial p s (hs (subset_closure hz)), ← hX z hz i]
        rfl
      intro φ hφ hφc hφs
      refine (integral_congr_ae (hval.mul .rfl)).trans ((hw φ hφ hφc hφs).trans ?_)
      exact congrArg Neg.neg (integral_congr_ae (hder.symm.mul .rfl))
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (V.continuous.continuousAt.tendsto.comp ht')
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
        ((L i).continuous.continuousAt.tendsto.comp ht')
  exact ⟨⟨Lp.memLp _, fun z => WithLp.toLp 2 (fun i => L i Z z),
      fun i => Lp.memLp _, hweak⟩, fun _ _ => rfl⟩

end BryantBlueprint
