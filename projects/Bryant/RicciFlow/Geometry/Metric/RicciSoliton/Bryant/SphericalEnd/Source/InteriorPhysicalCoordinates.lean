/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorFiniteCoordinateLipschitz
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.DisjointCoreNeighborhoods
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.GluedPhysicalCoordinates
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial

/-! # Actual smooth global coordinates on all finite physical second-zoom cores -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped ContDiff Manifold Topology ENNReal NNReal Function
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- In a Euclidean-embedded second-zoom slice, every retained stage sequence
admits global smooth physical coordinates agreeing exactly with the prescribed
Euclidean chart lifts on every one of the finitely many disjoint compact cores.
The Lipschitz bound is uniform in the selection of cores. -/
theorem ZoomAtlas.eventually_exists_physical_euclidean_coordinates (A : E.ZoomAtlas p)
    {s : ℝ} (hs : s < 0) {ns : ℕ → ℕ} (hm : StrictMono ns)
    (htw : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map ns))
      (A.terminalCorrespondence.reindex (Option.map ns)) ({0} ∪ {s}))
    (hc : ∀ n, s ∈ A.terminalCorrespondence.commonTimes (some (ns n)) none)
    (J : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩ → Euc 4) (hJ : Isometry J)
    {κ : Type*} [Finite κ] (i : κ → A.chartIndex) (ht : ∀ a, s ∈ (A.chart (i a)).lim.times)
    (L : ∀ a, Set (A.chart (i a)).lim.Carrier) (hL : ∀ a, IsCompact (L a))
    (hne : ∀ a, (L a).Nonempty)
    (hd : Pairwise (Disjoint on fun a => ((A.chart (i a)).lim.slice ⟨s, ht a⟩ '' L a :
      Set ((ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩)))) :
    ∀ᶠ n in atTop, ∃ Q : S.Space → Euc 4, ContMDiff (𝓡 4) (𝓡 4) ∞ Q ∧
      (∀ a, ∃ ha : s ∈ ((A.chart (i a)).chart (ns n)).times, ∀ x ∈ L a,
        Q (((A.chart (i a)).chart (ns n)).slice ⟨s, ha⟩ ((A.chart (i a)).toCarrier (ns n) x)).val =
          J ((A.chart (i a)).lim.slice ⟨s, ht a⟩ x)) ∧
      ∀ x y, edist (Q x) (Q y) ≤ (((4 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ≥0∞) *
        (4 * 2) * riemannianEDistOf ((E.slabSolution (A.index (ns n))).base.metric s) x y := by
  classical
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let K (a : κ) := A.chart (i a)
  let X (a : κ) := (K a).lim.Carrier
  let π (a : κ) := (K a).lim.slice ⟨s,ht a⟩
  let χ (a : κ) := J ∘ π a
  let : ∀ a, Nonempty (X a) := fun a => (hne a).to_subtype.map Subtype.val
  have hχ (a : κ) : IsLocalDiffeomorph (𝓡 (K a).lim.dim) (𝓡 4) ∞ (χ a) :=
    (A.chart_pullEuclidean (i a) ⟨s,ht a⟩ hs (hne a).choose J hJ).choose
  have hχo (a : κ) := (hχ a).isLocalHomeomorph.isOpenEmbedding_of_injective
    (hJ.injective.comp ((K a).lim.injective_slice ⟨s,ht a⟩))
  let T (a : κ) := χ a '' L a
  have hT (a : κ) : IsCompact (T a) := (hL a).image (hχ a).contMDiff.continuous
  have hdT : Pairwise (Disjoint on T) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp (hd hab) (mem_image_of_mem _ hx) ⟨y,hy,hJ.injective he⟩
  obtain ⟨D,hD,hsep⟩ := SphericalEnd.exists_disjoint_compact_core_neighborhoods T
    (fun a => range (χ a)) hT (fun a => (hχo a).isOpen_range) (fun _ => image_subset_range ..) hdT
  let L' (a : κ) := χ a ⁻¹' D a
  have heq (a : κ) : χ a '' L' a = D a := image_preimage_eq_of_subset (hD a).2.2
  have hL' (a : κ) : IsCompact (L' a) :=
    (hχo a).isEmbedding.isCompact_iff.mpr ((heq a).symm ▸ (hD a).1)
  have hsep' : Pairwise (Disjoint on fun a => (π a '' L' a :
      Set ((ofConjugateHeatFlowSupport ν).flow.Slice ⟨s,hs.le⟩))) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp (hsep hab) hx (by
      change J (π a x) ∈ D b
      rwa [← he])
  have hdist := A.eventually_finite_core_inverse_distance hs hm htw hc i ht L' hL' hsep'
  have hemb (a : κ) := hm.tendsto_atTop.eventually (A.eventually_physical_chart_pullMetric
    (i a) ⟨s,ht a⟩ hs (hne a).choose _ (hL' a) 0 zero_lt_one)
  filter_upwards [hdist,eventually_all.mpr hemb] with n hpair hn
  choose ha hinj hσ hmetric using hn
  let σ (a : κ) (x : X a) : S.Space :=
    (((K a).chart (ns n)).slice ⟨s,ha a⟩ ((K a).toCarrier (ns n) x)).val
  let P (a : κ) := partialDiffeomorphOfInjectiveLocalDiffeomorph (σ a) (hσ a) (hinj a)
  let O (a : κ) := σ a '' (χ a ⁻¹' interior (D a))
  let f (a : κ) := χ a ∘ (P a).symm
  have hO (a : κ) : IsOpen (O a) := (hσ a).isLocalHomeomorph.isOpenMap _
    (isOpen_interior.preimage (hχ a).contMDiff.continuous)
  have hf (a : κ) : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f a) (O a) := by
    apply (hχ a).contMDiff.comp_contMDiffOn
    exact (P a).contMDiffOn_invFun.mono (by
      rw [show (P a).target = range (σ a) from
        partialDiffeomorphOfInjectiveLocalDiffeomorph_target ..]
      exact image_subset_range ..)
  have hcut (a : κ) (x : X a) : f a (σ a x) = χ a x :=
    congrArg (χ a) ((P a).left_inv (show x ∈ (P a).source from mem_univ x))
  have hLip (a b : κ) : ∀ x ∈ O a, ∀ y ∈ O b,
      edist (f a x) (f b y) ≤ (2:ℝ≥0∞) *
        riemannianEDistOf ((E.slabSolution (A.index (ns n))).base.metric s) x y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hcut,hcut]
    change edist (J (π a x)) (J (π b y)) ≤ _
    rw [hJ.edist_eq]
    exact hpair a b (ha a) (ha b) x (show χ a x ∈ D a from interior_subset hx)
      y (show χ b y ∈ D b from interior_subset hy)
  let C := ⋃ a, σ a '' L a
  have hC : IsCompact C := isCompact_iUnion (fun a => (hL a).image (hσ a).contMDiff.continuous)
  have hCO : C ⊆ ⋃ a, O a := by
    intro z hz
    obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨a,x,(hD a).2.1 (mem_image_of_mem _ hx),rfl⟩
  obtain ⟨Q,hQ,hmark,hQL⟩ := SphericalEnd.exists_smooth_coordinates_from_physical_patches
    ((E.slabSolution (A.index (ns n))).base.metric s) (by norm_num : (0:ℝ≥0)<2) O hO f hf
    hLip hC.isClosed hCO
  refine ⟨Q,hQ,?_,by simpa only [Nat.cast_ofNat,ENNReal.coe_ofNat] using hQL⟩
  intro a
  refine ⟨ha a,?_⟩
  intro x hx
  exact (hmark a (σ a x) ⟨mem_iUnion.mpr ⟨a,mem_image_of_mem _ hx⟩,
    ⟨x,(hD a).2.1 (mem_image_of_mem _ hx),rfl⟩⟩).eq_of_nhds.trans (hcut a x)

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
