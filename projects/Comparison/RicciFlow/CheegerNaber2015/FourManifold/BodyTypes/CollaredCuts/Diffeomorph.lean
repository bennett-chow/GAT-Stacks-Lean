import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Transfer

/-! The genuine smooth compact body diffeomorphism preserves its marked quotient collars. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
open DifferentialGeometry.Topology.Morse
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => bodyMorseCoordinates 4
local notation "Half" => morseModelWithCornersHalfSpace 3
variable {M N : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 4) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 4) M} {g' : SmoothRiemannianMetric (𝓡 4) N}
    {J : Type} [Fintype J]

/-- Smooth equivalence of the native compact bodies, with exact agreement on the retained
portion of each original two-sided angular collar, including its central boundary slice. -/
def EquivalentCollaredFourBodyCuts (h : J → MarkedBodyEnd g) (k : J → MarkedBodyEnd g')
    (D : (j : J) → (h j).Q.Q ≃ (k j).Q.Q) :
    let f := jointBodyCut fun j => (h j).face
    let f' := jointBodyCut fun j => (k j).face
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) → (hf' : ContMDiff I 𝓘(ℝ) ∞ f') →
    (hr : ∀ x, f x = 0 → ¬ IsCriticalPointAt I f x) →
    (hr' : ∀ y, f' y = 0 → ¬ IsCriticalPointAt I f' y) → Prop := by
  intro f f' hf hf' hr hr'
  let := manifoldSublevelChartedSpace I f 0 hf hr
  let := manifoldSublevelChartedSpace I f' 0 hf' hr'
  exact ∃ d : SublevelSpace f 0 ≃ₘ⟮Half, Half⟯ SublevelSpace f' 0,
    (∀ z, f' (d z).val = 0 ↔ f z.val = 0) ∧ ∀ j q, q ∈ roundShell (h j).Q (383 / 256) (385 / 256) →
      ∀ z : SublevelSpace f 0, z.val = (h j).embedding q →
        (d z).val = (k j).embedding (q.1, D j q.2)

variable [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

theorem equivalent_collared_cuts_of_original_transfer (h : J → MarkedBodyEnd g)
    (k : J → MarkedBodyEnd g') (hl : ∀ j, (h j).level = 3 / 2) (hl' : ∀ j, (k j).level = 3 / 2)
    (hs : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion)
    (hs' : Pairwise fun i j => Disjoint (k i).endRegion (k j).endRegion)
    (hside : ∀ j, (h j).side = (k j).side) (D : (j : J) → (h j).Q.Q ≃ (k j).Q.Q)
    (T : M → N) (F : N ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) (U : TopologicalSpace.Opens M)
    (hinj : InjOn T U) (hlocal : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ T U)
    (hD : ∀ y, (∀ j, y ∉ (k j).embedding '' roundShell (k j).Q (191 / 128) (193 / 128)) → F y = y)
    (hT : ∀ j q, q ∈ roundShell (h j).Q (383 / 256) (385 / 256) →
      F (T ((h j).embedding q)) = (k j).embedding (q.1, D j q.2)) :
    let f := jointBodyCut fun j => (h j).face
    let f' := jointBodyCut fun j => (k j).face
    ∀ (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
      (hr : ∀ x, f x = 0 → ¬ IsCriticalPointAt I f x)
      (hr' : ∀ y, f' y = 0 → ¬ IsCriticalPointAt I f' y),
      (∀ x, f x ≤ 1 / 16 → x ∈ U) → (∀ y, f' y ≤ 1 / 16 → y ∈ T '' U) →
      (∀ x ∈ U, |f' (T x) - f x| < 1 / 128) →
      EquivalentCollaredFourBodyCuts h k D hf hf' hr hr' := by
  intro f f' hf hf' hr hr' hin hcap hmark
  let P := F ∘ T
  have hP : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ P U :=
    fun x => IsLocalDiffeomorphAt.comp (𝓡 4) _ (hlocal x) (F.isLocalDiffeomorph _)
  have hres := isLocalDiffeomorph_restrict_open U hP
  let W := hres.image
  let e := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage
    (fun z : U => P z.val) hres
    (fun x y he => Subtype.ext (hinj x.property y.property (F.injective he)))
  let e' := bodyMorseDiffeomorph e
  obtain ⟨hsign,hzero,himage⟩ := marked_body_transfer_identifies_cut h k hl hl' hs hs' hside D T F U
    hinj (fun x hx => (hlocal ⟨x,hx⟩).contMDiffAt.continuousAt.continuousWithinAt)
    hD hT hin hcap hmark
  have hW (y : N) (hy : f' y ≤ 0) : y ∈ W := by
    obtain ⟨x,hx,he⟩ := himage y hy
    exact ⟨⟨x,hx⟩,he⟩
  have hrel : HasRelativeSublevelDiffeomorph I univ (fun x : U => f x.val)
      (fun x : U => f' (e' x).val) := by
    refine ⟨id,id,contMDiff_id,contMDiff_id,fun _ _ => ⟨rfl,rfl⟩,
      fun x hx => ⟨(hsign x.val x.property).mp hx,rfl⟩,
      fun x hx => ⟨(hsign x.val x.property).mpr hx,rfl⟩,fun x => (hzero x.val x.property).mp,
      fun x => (hzero x.val x.property).mpr⟩
  obtain ⟨d,he,hd⟩ := exists_sublevel_diffeomorph_of_open_comparison U W e' hf hf' hr hr'
    (fun x hx => hin x (hx.trans (by norm_num))) hW univ hrel
  exact ⟨d,hd,fun j q hq z hz => (he z (mem_univ _)).trans
    ((congrArg P hz).trans (hT j q hq))⟩

end DifferentialGeometry.FourManifold
