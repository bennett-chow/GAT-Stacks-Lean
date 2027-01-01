/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialReference

/-! # The regular chart equation from a compact smooth step -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩

local notation "Sc" => C^∞⟮I, G; ℝ⟯
open MeasureTheory.RegularMassChart


open private closed_add ddc_closed from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

omit [CompactSpace G] in
/-- The log reference is measurable even for a varying frame. Its
difference with each log determinant is continuous by metric comparison. -/
theorem spatial_frame (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (C : RegularMassChart Ω S n) (e : Ω → Module.Basis κ ℂ E) (A : Form E Ω 2)
    (h : SmoothRiemannianMetric I G) (W : Ω → ℝ) (σ : Measure Ω) :
    SpatialFrame Ω C e A h W σ := by
  unfold SpatialFrame
  intro K μ R chart closed hp hw mk law
  let h₀ := h.restrictOpen Ω
  have pk (x : Ω) : 0 < K x := div_pos (klt_coefficient_pos _ _ _) (by positivity)
  have dens : μ = σ.withDensity (fun x => ENNReal.ofReal (Real.exp (R x))) := by
    have meas : Measurable (fun x => ENNReal.ofReal (W x)) :=
      ENNReal.measurable_ofReal.comp hw.measurable
    have measK : Measurable (fun x => ENNReal.ofReal (K x)) :=
      ENNReal.measurable_ofReal.comp mk
    have base : μ = (kahlerVolume h₀).withDensity (fun x => ENNReal.ofReal (W x)) := by
      unfold kahlerVolume
      rw [← withDensity_mul _ measurable_const meas]
      unfold μ adaptedVolume
      apply congrArg
      funext x
      exact ENNReal.ofReal_mul (by positivity)
    rw [base, law,
      ← withDensity_mul _ measK meas]
    apply congrArg
    funext x
    change ENNReal.ofReal (K x) * ENNReal.ofReal (W x) =
      ENNReal.ofReal (Real.exp (Real.log (K x * W x)))
    rw [Real.exp_log (mul_pos (pk x) (hp x)), ENNReal.ofReal_mul (pk x).le]
  refine ⟨⟨(mk.mul hw.measurable).log, dens, ?_⟩, ?_⟩
  · intro u smooth pos
    obtain ⟨hu, du⟩ := centered_levi C A e chart u smooth
    let B := A + manifoldDdc J u hu
    have hB : IsClosedReal11 B := closed_add _ _ closed (ddc_closed ⟨u, hu⟩)
    have strict (x : Ω) : PosAt B x := by
      intro v hv
      refine (du x v).symm ▸ ?_
      have hn : star ((e x).equivFun v) ≠ 0 :=
        star_ne_zero.mpr ((e x).equivFun.map_ne_zero_iff.mpr hv)
      exact mul_pos two_pos (Complex.lt_def.mp ((pos x).dotProduct_mulVec_pos hn)).1
    let g := formMetric B hB.2 strict
    have mg : MetricOfForm g B := metricOfForm_formMetric B hB.2 strict
    have pair (x : Ω) : FrameQuadratic (e x) g x (C.spatialMatrix u x) :=
      fun w => (mg x w w).trans (du x w)
    have iden : C.volumeSpeed R u = fun x => 2 * Real.log (riemannianVolumeDensity h₀ g x / W x) :=
      funext fun x => spatial_speed Ω C e h W g u x (hp x) (pos x) (pair x)
    rw [iden]
    exact continuous_const.mul (((riemannianVolumeDensity_contMDiff h₀ g).continuous.div hw
      (fun x => (hp x).ne')).log (fun x => (div_pos (riemannianVolumeDensity_pos _ _ _)
        (hp x)).ne'))
  · rintro g u d hg smooth pos ⟨hu, form⟩ hd mass
    obtain ⟨_, du⟩ := centered_levi C A e chart u smooth
    funext x
    have pair : FrameQuadratic (e x) g x (C.spatialMatrix u x) := by
      intro v
      refine Eq.trans ?_ (du x v)
      rw [← form]
      exact ((canonicalFundamentalForm_apply g hg x v (J x v)).trans (hg x v v)).symm
    exact (speed_of_measure h₀ g W d hw hp hd mass x).trans
      (spatial_speed Ω C e h W g u x (hp x) (pos x) pair).symm


end MMPCheck.Projective
end
