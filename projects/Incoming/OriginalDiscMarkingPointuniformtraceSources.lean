/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointuniformtrace
import OriginalDiscMarkingPointmaximalSources

/-! # Uniform terminal trace for the original heat rows -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Uniform terminal trace for the original heat rows. -/
def nativeDiscIsoMarkingPointuniformtraceContract : Prop :=
  nativeDiscIsoMarkingPointmaximalContract.{uChart, uResolution} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [ChartedSpace F U]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space U] [T2Space V] [SigmaCompactSpace U] [SigmaCompactSpace V]
    [ConnectedSpace U] [ConnectedSpace V] [MeasurableSpace V]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := U) D)
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D) (T : ℝ) (i : U → V),
    nativeDiscPointForward F i → nativeDiscPointTransport i A.family.metric S.family.metric →
    nativeDiscPointProperMove i S.family.metric A.family.metric T →
    IsSolutionOn S → nativeVarianceGeometry S 0 T →
    ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
      {W N : Type*} [TopologicalSpace N] (p : V → N)
      (e : X ≃ₜ N) (G : ℝ → N → N → ℝ) (q : W → N) (j : W → V),
      nativeDiscPointJoint A.family.metric T p e G → DenseRange q → (∀ x, p (j x) = q x) →
    ∀ Q, nativeDiscHeatEvolution A T Q →
    ∀ s ∈ Ioo 0 T, ∀ (μ : Measure V) (k : N → Lp ℝ 2 μ),
      nativeDiscRowTrace μ q j T (Q s) k →
      nativeDiscPointUniformTrace μ p T (Q s) k ∧
      ∀ f : V →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x y, |Q s t f y - Q s t f x| ≤
        Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) * (riemannianEDistOf (A.family.metric t) x y).toReal

open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.DivergenceTheorem
open private proper_clock from OriginalScalarPathsSources
open private heat_restrict from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
open private edge_ball from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatEdge

/-- Compare to constants on the resolution. The delayed spatial bound
extends by the proper dense isometry before taking the marked limit. -/
theorem native_disc_iso_marking_pointuniformtrace :
    nativeDiscIsoMarkingPointuniformtraceContract := by
  refine ⟨native_disc_iso_marking_pointmaximal, ?_⟩
  intro F _ _ _ U V _ _ _ _ _ _ _ _ _ _ _ _ _ D S A T i hi hmetric hmove hS hg
    X _ _ _ W N _ p e G q j hjoint hq hpq Q hQ s hs μ k hk
  obtain ⟨_, O, a, _, ha⟩ := hi
  let b : U ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ O :=
    ⟨a.toEquiv, SchwarzPotential.contMDiff_real_of_complex a.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex a.symm.contMDiff⟩
  have hi : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i := by
    have he : i = (Subtype.val : O → V) ∘ b := (funext ha).symm
    rw [he]
    intro x
    exact (b.isLocalDiffeomorph x).comp 𝓘(ℝ, F) V (isLocalDiffeomorph_subtype_val O (b x))
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  obtain ⟨_, hgeom, _, _, hsl⟩ := proper_clock S hg hs.1 hs.2
  obtain ⟨hc, hcmp⟩ := native_continuous_heat_trace S hS s T hsl
  have hsp (f : V →ᵇ ℝ) (t : ℝ) (ht : t ∈ Ioo s T) (x y : V) :
      |Q s t f y - Q s t f x| ≤ Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) *
        (riemannianEDistOf (A.family.metric t) x y).toReal := by
    obtain ⟨hpath, hinit⟩ := hQ s hs f
    have hw := heat_restrict S A i hi (fun r _ => hmetric r) hpath
    obtain ⟨u, hu, he⟩ := hw.2.1
    change ∀ r ∈ Ioo s T, ∀ z, Q s r f (i z) = u r z at he
    have h₀ (z : U) : |Q s s f (i z)| ≤ ‖f‖ := by
      rw [hinit, ← Real.norm_eq_abs]
      exact f.norm_coe_le_norm _
    have hB (r) (hr : r ∈ Ioo s T) (z : U) : |u r z| ≤ ‖f‖ := by
      rw [← he r hr z]
      exact abs_le.mpr
        ⟨((hcmp _ (hc (-‖f‖))).2.2 _ hw).2 (fun w => (abs_le.mp (h₀ w)).1) r
          ⟨hr.1.le, hr.2⟩ z,
         ((hcmp _ hw).2.2 _ (hc ‖f‖)).2 (fun w => (abs_le.mp (h₀ w)).2) r
          ⟨hr.1.le, hr.2⟩ z⟩
    let v : ℝ → C^∞⟮𝓘(ℝ, F), U; ℝ⟯ := fun _ => ContMDiffMap.const (‖f‖ ^ 2)
    have hv : nativeInteriorHeat S s T v := by
      refine ⟨contMDiffOn_const, ?_⟩
      intro r _ z
      unfold v
      rw [Δ_g_const]
      exact hasDerivAt_const _ _
    have hj (r) (hr : r ∈ Ioo s T) (z) : u r z ^ 2 ≤ v r z := by
      change u r z ^ 2 ≤ ‖f‖ ^ 2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB r hr z) 2
    let C := ‖f‖ ^ 2 / (2 * (t - s))
    let g := S.family.metric t
    have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sub_nonneg.mpr ht.1.le))
    have hm (z : U) : normGradSqFun g (u t) z ≤ C := by
      apply (le_div_iff₀' (mul_pos two_pos (sub_pos.mpr ht.1))).mpr
      exact (native_log_variance S hS s T hgeom u v hu hv hj ‖f‖ (norm_nonneg _) hB t ht z).trans
        (sub_le_self _ (sq_nonneg _))
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace U := g.toPseudoMetricSpace
    let : PseudoMetricSpace V := (A.family.metric t).toPseudoMetricSpace
    obtain ⟨hiso, hd, _⟩ := hmove.2 t ⟨hs.1.trans ht.1, ht.2⟩
    rw [← (A.family.metric t).toPseudoMetricSpace_edist, ← dist_edist]
    refine hd.induction_on₂ (p := fun z w => |Q s t f w - Q s t f z| ≤
      Real.sqrt C * dist z w) ?_ ?_ x y
    · exact isClosed_le (((Q s t f).continuous.comp continuous_snd).sub
        ((Q s t f).continuous.comp continuous_fst)).abs
        (continuous_const.mul (continuous_fst.dist continuous_snd))
    intro z w
    rw [he t ht, he t ht, hiso.dist_eq, dist_edist, g.toPseudoMetricSpace_edist]
    let d := (riemannianEDistOf g z w).toReal
    have hn : 0 ≤ d := ENNReal.toReal_nonneg
    have hed := edge_ball g ((u t).contMDiff.of_le (by decide)) z w hn
      (lt_add_one d) (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g z w)).symm.le hC
      (fun a _ => hm a)
    apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
    rwa [mul_pow, Real.sq_sqrt hC, mul_comm]
  refine ⟨native_disc_marking_pointuniformtrace A.family.metric T p e G q j hjoint hq hpq
    μ (Q s) k hk ?_, hsp⟩
  intro f
  obtain ⟨r, hsr, hrt⟩ := exists_between hs.2
  refine ⟨Real.sqrt (‖f‖ ^ 2 / (2 * (r - s))), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hrt] with t ht
  intro x y
  exact (hsp f t ⟨hsr.trans ht.1, ht.2⟩ x y).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos two_pos (sub_pos.mpr hsr))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1.le _) zero_le_two)))
    ENNReal.toReal_nonneg)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointuniformtrace))

end DifferentialGeometry.PDE.RicciFlow
end
