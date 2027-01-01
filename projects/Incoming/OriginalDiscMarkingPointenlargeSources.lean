/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointenlarge
import OriginalDiscMarkingPointcurveorderSources

/-! # Restoring the terminal completion across omitted smooth centers -/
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

/-- Restoring the terminal completion across omitted smooth centers. -/
def nativeDiscIsoMarkingPointenlargeContract : Prop :=
  nativeDiscIsoMarkingPointcurveorderContract.{uChart, uResolution} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (T : ℝ) (t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
    let D := RealTimeInterval.openInterval 0 T t₀ ht
    let S : SolutionOn (I := 𝓘(ℝ, F)) (M := V) D := { base := { metric := h } }
    IsSolutionOn S → (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
  ∀ (Z O : TopologicalSpace.Opens V) [Nonempty Z] [PreconnectedSpace Z] [PreconnectedSpace O]
    (hle : Z ≤ O) (g : SmoothRiemannianMetric 𝓘(ℝ, F) Z)
    {N : Type*} [TopologicalSpace N] [T2Space N] (q : V → N) (G : ℝ → N → N → ℝ),
    let i : Z → O := TopologicalSpace.Opens.inclusion hle
    Continuous q → nativeDiscPrincipalRange F (Set.range i) →
    nativeDiscPointMetricLimit h T Z g →
    nativeDiscPointEnlarge Z g (fun z => q z.val) T G →
    ∀ b : SmoothRiemannianMetric 𝓘(ℝ, F) V,
      (∀ s ∈ Ioo 0 T, ∀ K : Set V, IsCompact K → K ⊆ O →
        ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Ico s T, ∀ y ∈ K, ∀ v : TangentSpace 𝓘(ℝ, F) y,
          l * b.inner y v v ≤ (h t).inner y v v ∧ (h t).inner y v v ≤ L * b.inner y v v) →
      ∃ k, nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T ∧
        (∀ k', nativeDiscPointMetricLimit h T O k' → k' = k) ∧
        nativeDiscPointEnlarge O k (fun y => q y.val) T G

open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

private lemma local_regular_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T)
    (b : SmoothRiemannianMetric 𝓘(ℝ, F) Y) :
    let D := RealTimeInterval.openInterval 0 T t₀ ht
    let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
    IsSolutionOn S → (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    (∀ s ∈ Ioo 0 T, ∀ K : Set Y, IsCompact K →
      ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Ico s T, ∀ y ∈ K, ∀ v : TangentSpace 𝓘(ℝ, F) y,
        l * b.inner y v v ≤ (g t).inner y v v ∧ (g t).inner y v v ≤ L * b.inner y v v) →
    ∃ k, nativeDiscPointLimit g k T := by
  intro D S hS hk hb
  have hT := ht.1.trans ht.2
  have hfirst (x : Y) :
      let r := chartAt F x
      let H := fun t => pullbackMetricCoefficients (g t) r.symm
      ∀ V : Set F, IsCompact V → V ⊆ r.target → ∀ σ ∈ Ioo 0 T,
        ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
          (∀ u, ‖u‖ ^ 2 ≤ R * H t z u u ∧ H t z u u ≤ R * ‖u‖ ^ 2) ∧
          (H t z).IsInvertible ∧ ‖H t z‖ ≤ R ∧ ‖(H t z).inverse‖ ≤ R ∧
          ‖fderiv ℝ (H t) z‖ ≤ C ∧ ‖fderiv ℝ (fun p => (H t p).inverse) z‖ ≤ R ^ 2 * C := by
    intro r H V hV hsub σ hσ
    obtain ⟨s, hs, hsσ⟩ := exists_between hσ.1
    have horder := hb s ⟨hs, hsσ.trans hσ.2⟩
    have hclip : Ico s T ⊆ D.regular := fun _ h => ⟨hs.trans_le h.1, h.2⟩
    obtain ⟨R, C, hr, hC, hbound⟩ :=
      native_disc_interior_first S hS hk b univ s T isOpen_univ hclip
        (fun K hK _ => horder K hK)
        x V hV (fun _ hz => ⟨hsub hz, mem_univ _⟩) σ ⟨hsσ, hσ.2⟩
    refine ⟨R, C, hr, hC, ?_⟩
    intro t ht' z hz'
    obtain ⟨hord, hjet⟩ := hbound t ht' z hz'
    exact ⟨hord, native_disc_first_norm (g t) x z (hsub hz') R C hr hC hord hjet⟩
  have hcharts (x : Y) :
      let r := chartAt F x
      let H := fun t => pullbackMetricCoefficients (g t) r.symm
      ∃ Q, nativePositiveChart r.target Q ∧ TendstoLocallyUniformlyOn H Q (𝓝[<] T) r.target ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (H t))
        (iteratedFDeriv ℝ k Q) (𝓝[<] T) r.target ∧
        ∀ V : Set F, IsCompact V → V ⊆ r.target → ∀ σ ∈ Ioo 0 T,
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
            ‖iteratedFDeriv ℝ k Q z - iteratedFDeriv ℝ k (H t) z‖ ≤ B * (T - t) := by
    intro r H
    let b' := Tensor.Coordinates.chartModelBasis F
    obtain ⟨hs, heq⟩ := native_disc_metric_equation S hS hk x
    have hsys := native_disc_metric_system b' H 0 T r.target r.open_target hs heq (hfirst x)
    have hb' (K : Set F) (hK : IsCompact K) (hsub : K ⊆ r.target) (σ : ℝ)
        (hσ : σ ∈ Ioo 0 T) :
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ K, ‖fderiv ℝ (H t) z‖ ≤ B := by
      obtain ⟨R, C, _, hC, hB⟩ := hfirst x K hK hsub σ hσ
      exact ⟨C, hC, fun t ht' z hz' => (hB t ht' z hz').2.2.2.2.1⟩
    obtain ⟨H₀, hreg, hlim, hrate⟩ :=
      native_disc_smooth_limit.{_, 0} b' (nativeDiscDual b') (nativeDiscMetricSource b')
        H H 0 T r.target _ hT hsys hb'
    have hpos : nativePositiveChart r.target H₀ := by
      refine native_disc_chart_limit r.target r.target T H H₀ r.open_target
        Subset.rfl hreg ?_ ?_ hlim (hrate 1).1
      · obtain ⟨Q, _, he', _, hQ⟩ := native_disc_physical_rates S hS hk x
        filter_upwards [Ioo_mem_nhdsLT hT] with t ht'
        exact ⟨Q t, (hQ t ht').1, fun z hz' => he' t ht' z hz'⟩
      intro z hz'
      obtain ⟨R, C, hr, _, hB⟩ :=
        hfirst x {z} isCompact_singleton (singleton_subset_iff.mpr hz') t₀ ht
      refine ⟨R, hr, ?_⟩
      filter_upwards [Ico_mem_nhdsLT ht.2] with t ht'
      exact fun v => ((hB t ht' z (mem_singleton z)).1 v).1
    exact ⟨H₀, hpos, hlim, hrate⟩
  obtain ⟨h, hh⟩ := native_disc_marking_pointlimit g T hcharts
  exact ⟨h, hh⟩

/-- Use the compact bounds only inside the larger open. Neither the
resolution centers nor an artificial boundary need separate jet data. -/
theorem native_disc_iso_marking_pointenlarge :
    nativeDiscIsoMarkingPointenlargeContract := by
  refine ⟨native_disc_iso_marking_pointcurveorder, ?_⟩
  intro F _ _ _ V _ _ _ _ _ h T t₀ ht D S hS hk Z O _ _ _ hle g N _ _ q G i hq hp hg hm b hb
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) O.isOpen)
  obtain ⟨k, hlim⟩ := local_regular_limit (fun t => (h t).restrictOpen O) T t₀ ht
    (b.restrictOpen O) (isSolutionOn_restrictOpen S hS O)
    (fun t h' => kahler_open (h t) (hk t h') O) (by
      intro s hs K hK
      obtain ⟨l, L, hl, hL, hcomp⟩ :=
        hb s hs _ (hK.image continuous_subtype_val) (by
          rintro _ ⟨x, _, rfl⟩
          exact x.property)
      refine ⟨l, L, hl, hL, ?_⟩
      intro t ht' y hy v
      simp only [SmoothRiemannianMetric.restrictOpen_inner]
      exact hcomp t ht' y.val ⟨y, hy, rfl⟩ v)
  refine ⟨k, hlim, ?_, ?_⟩
  · intro k' hk'
    apply SmoothRiemannianMetric.ext_inner
    exact fun x v w => tendsto_nhds_unique (hk' x v w) (hlim.1 x v w)
  exact (native_disc_marking_pointenlarge h T (ht.1.trans ht.2) Z O hle g q G hq hp hg hm
    k hlim.1).2.2.2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointenlarge))

end DifferentialGeometry.PDE.RicciFlow
end
