/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import OriginalDiscMarkingPointrowsSources

/-! # Compact terminal regularity from uniform metric comparison -/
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

open FCapacityCanonicalApproximation
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution

/-- Compact terminal regularity from uniform metric comparison. -/
def nativeDiscIsoMarkingPointlimitContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (w : ι → A), (∀ i, w i ∈ 𝒜 1) →
    Algebra.adjoin (𝒜 0) (Set.range w) = ⊤ →
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') [IsSeparated π]
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s']
      [LocallyOfFiniteType (π ≫ s')] [IsProper ((p₀ ≫ π) ≫ s')]
      (f : X' ⟶ Spec (CommRingCat.of (𝒜 0))) [IsSeparated f]
      (j : M ⟶ Proj 𝒜) [IsClosedImmersion j],
      (p₀ ≫ π) ≫ f = j ≫ Proj.toSpecZero 𝒜 →
      (∃ O : X.Opens, Nonempty O ∧ IsIso (p₀ ∣_ O)) →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
        (pts : Y ≃ {g : Spec (CommRingCat.of ℂ) ⟶ M // g ≫ (p₀ ≫ π) ≫ s' = 𝟙 _}),
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      nativeDiscPointDimension m 1 →
      ∀ {δ : Type*} (D₀ : δ → M.Opens) (z : δ → M),
      (∀ i, (D₀ i : Set M) = (closure {z i})ᶜ) →
      (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
      IsIso p₀ ∧ IsIso π ∧ nativeDiscPointDomain p₀ m = ⊤ ∧ IsEmpty δ ∧
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {g : Spec (CommRingCat.of ℂ) ⟶ X' // g ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm
        ⟨(pts y).val ≫ (p₀ ≫ π), by rw [Category.assoc, (pts y).property]⟩
      Continuous q → ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
        (∀ a : N, {y | q y = a} = {e.symm a}) ∧
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
          [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [PreconnectedSpace Y]
          (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
          (b : SmoothRiemannianMetric 𝓘(ℝ, F) Y),
          let D := RealTimeInterval.openInterval 0 T t₀ ht
          let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
          IsSolutionOn S → (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
          (∀ s ∈ Ioo 0 T, ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
            ∀ t ∈ Ico s T, ∀ x : Y, ∀ v : TangentSpace 𝓘(ℝ, F) x,
              l * b.inner x v v ≤ (g t).inner x v v ∧
                (g t).inner x v v ≤ L * b.inner x v v) →
          letI : MeasurableSpace Y := borel Y
          letI : BorelSpace Y := ⟨rfl⟩
          let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
          let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
          ∃ h, nativeDiscPointLimit g h T ∧
          nativeDiscPointLength d (fun x y => (riemannianEDistOf h x y).toReal) T ∧
          nativeBumpGeometry S T univ ∧
          (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) ∧
          nativeDiscHeatControl S T ∧
          ∃ P, nativeDiscPointHeat S T P ∧ nativeDiscPointCaloric d T P ∧
          nativeDiscPointPeak μ (Module.finrank ℝ F) T P ∧
          ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
            let ν := fun s y => nativeRowMeasure (μ s) (k s y)
            nativeDiscPointFocus S q T ν ∧ nativeDiscPointSpread q d ν T ∧
            let G := fun s y z =>
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscCompletedGap (ν s y) (ν s z)
            let : PseudoMetricSpace Y := h.toPseudoMetricSpace
            nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G

/-- Use uniform comparison on the entire compact source from an
earlier positive clock, then apply the marked result to the limit. -/
theorem native_disc_iso_marking_pointlimit :
    nativeDiscIsoMarkingPointlimitContract 𝒜 := by
  intro ι _ w hw hgen M X X' _ _ _ p₀ π _ s' _ _ _ f _ j _ he hO hV hn hn' Y _ _ pts m
    hdim δ D₀ z hz hD
  obtain ⟨hp, hπ, hall, hδ, hpoint⟩ := native_disc_iso_marking_pointrows 𝒜 w hw hgen
    p₀ π s' f j he hO hV hn hn' pts hdim D₀ z hz hD
  refine ⟨hp, hπ, hall, hδ, ?_⟩
  intro N _ _ tar q hq
  obtain ⟨e, he, hf, hstep⟩ := hpoint tar hq
  refine ⟨e, he, hf, ?_⟩
  intro F _ _ _ _ _ _ _ T t₀ ht g b D S hS hk hb d μ
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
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
    obtain ⟨l, L, hl, hL, horder⟩ := hb s ⟨hs, hsσ.trans hσ.2⟩
    have hclip : Ico s T ⊆ D.regular := fun _ h => ⟨hs.trans_le h.1, h.2⟩
    obtain ⟨R, C, hr, hC, hbound⟩ :=
      native_disc_interior_first S hS hk b univ s T isOpen_univ hclip
        (fun K _ _ => ⟨l, L, hl, hL, fun t ht y _ => horder t ht y⟩)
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
  refine ⟨h, hh, hstep S h t₀ T ht.2 hT Subset.rfl hS ?_ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hT] with t ht' using hk t ht'
  exact fun x V hV hsub => (hh.2 x).2 V hV hsub t₀ ht

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointlimit))

end DifferentialGeometry.PDE.RicciFlow
end
