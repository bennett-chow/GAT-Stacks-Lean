import IndexTheory.DeRham.OrientedBallDiffeomorph
import IndexTheory.DeRham.OrientedBallExistence
import DifferentialGeometry.Topology.Manifold.SphereOrientation
import DifferentialGeometry.Geometry.Metric.Construction.BumpExtension
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import IndexTheory.Geometry.CompactRiemannianMetric
import DifferentialGeometry.Topology.SigmaCompactOpen

/-!
# A closed isometric local model of an oriented Riemannian four-manifold

`exists_isoModel`: for every point `p` of an oriented Riemannian four-manifold `(U, g, o)` there
are a metric `gN` and an orientation `oN` on the four-sphere `S⁴`, open sets `V ∋ p` in `U` and
`V'` in `S⁴`, an orientation-preserving diffeomorphism `Ψ : V ≃ V'`, and an open `W ∋ p` inside
`V` on which `Ψ` is an isometry. Analysis that needs a closed manifold (parametrices, heat
semigroups) can then be done on `(S⁴, gN, oN)` and transported back near `p`.
-/

noncomputable section

open Set Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-- The model closed manifold `S⁴`. -/
abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1

/-! ### Oriented balls with a prescribed common domain -/

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

/-- Shrink the domain of an oriented ball parametrization. -/
def restrictBall (ψ : DeRham.OrientedBallParam m o) (Ω : Set (Fin (m + 1) → ℝ)) (hΩ : IsOpen Ω)
    (hΩsub : Ω ⊆ ψ.domain) (hball : Metric.closedBall (0 : Fin (m + 1) → ℝ) 1 ⊆ Ω)
    (htau : ∀ x ∈ DeRham.stdSimplexAff (m + 1), DeRham.tauMap (m + 1) x ∈ Ω) :
    DeRham.OrientedBallParam m o where
  domain := Ω
  isOpen_domain := hΩ
  closedBall_subset := hball
  tauMap_mem := htau
  toFun := ψ.toFun
  contMDiffOn := ψ.contMDiffOn.mono hΩsub
  injOn := ψ.injOn.mono hΩsub
  isOpen_image := fun U hU hUo => ψ.isOpen_image U (hU.trans hΩsub) hUo
  orientation_eq := fun y hy => ψ.orientation_eq y (hΩsub hy)

end Restrict

/-! ### The isometric model -/

section Model

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U] [T2Space U]

/-- An orientation-preserving diffeomorphism `Ψ` from an open neighbourhood `V` of `p` in `U` onto
an open subset `V'` of the closed oriented Riemannian model `(S⁴, gN, oN)`, isometric on an open
`W ∋ p`. -/
structure IsoModel (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4) (p : U) where
  gN : SmoothRiemannianMetric 𝓘₄ S4
  oN : ManifoldOrientation 𝓘₄ S4 4
  V : Opens U
  V' : Opens S4
  Ψ : V ≃ₘ⟮𝓘₄, 𝓘₄⟯ V'
  preserves : Ψ.preservesOrientation (o.restrictOpen V) (oN.restrictOpen V')
  W : Set U
  isOpen_W : IsOpen W
  mem_W : p ∈ W
  W_subset : W ⊆ V
  isometry : ∀ x : V, (x : U) ∈ W → ∀ v w : TangentSpace 𝓘₄ x,
    (gN.restrictOpen V').inner (Ψ x) (mfderiv 𝓘₄ 𝓘₄ Ψ x v) (mfderiv 𝓘₄ 𝓘₄ Ψ x w) =
      (g.restrictOpen V).inner x v w


/-- **Closed isometric local models exist** at every point. -/
theorem exists_isoModel (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4)
    (p : U) : Nonempty (IsoModel g o p) := by
  classical
  let oN : ManifoldOrientation 𝓘₄ S4 4 := sphereOrientation 4 (by norm_num)
  obtain ⟨ψU, hψU⟩ := DeRham.exists_orientedBallParam (m := 3) o p
  let q : S4 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨ψS, -⟩ := DeRham.exists_orientedBallParam (m := 3) oN q
  -- a common domain
  let Ω := ψU.domain ∩ ψS.domain
  have hΩ : IsOpen Ω := ψU.isOpen_domain.inter ψS.isOpen_domain
  let φU := restrictBall ψU Ω hΩ inter_subset_left
    (subset_inter ψU.closedBall_subset ψS.closedBall_subset)
    (fun x hx => ⟨ψU.tauMap_mem x hx, ψS.tauMap_mem x hx⟩)
  let φS := restrictBall ψS Ω hΩ inter_subset_right
    (subset_inter ψU.closedBall_subset ψS.closedBall_subset)
    (fun x hx => ⟨ψU.tauMap_mem x hx, ψS.tauMap_mem x hx⟩)
  let V : Opens U := φU.imageOpens
  let V' : Opens S4 := φS.imageOpens
  let Ψ : V ≃ₘ⟮𝓘₄, 𝓘₄⟯ V' := φU.diffeomorph.symm.trans φS.diffeomorph
  have hpres : Ψ.preservesOrientation (o.restrictOpen V) (oN.restrictOpen V') :=
    Diffeomorph.preservesOrientation_trans
      (Diffeomorph.preservesOrientation_symm φU.diffeomorph_preservesOrientation)
      φS.diffeomorph_preservesOrientation
  have h0Ω : (0 : Fin (3 + 1) → ℝ) ∈ Ω :=
    ⟨ψU.closedBall_subset (Metric.mem_closedBall_self zero_le_one),
      ψS.closedBall_subset (Metric.mem_closedBall_self zero_le_one)⟩
  have hpV : p ∈ (V : Set U) := ⟨0, h0Ω, hψU⟩
  let p' : V := ⟨p, hpV⟩
  -- the metric on `V'` making `Ψ` an isometry, and its extension to `S⁴`
  let gV' : SmoothRiemannianMetric 𝓘₄ V' := Diffeomorph.pullbackMetricCross (g.restrictOpen V) Ψ.symm
  have hgV' : Diffeomorph.pullbackMetricCross gV' Ψ = g.restrictOpen V :=
    (Diffeomorph.pullbackMetricCross_symm_eq_iff (Φ := Ψ)).mpr rfl
  let R : SmoothRiemannianMetric 𝓘₄ S4 := (IndexTheory.Geometry.nonempty_smoothRiemannianMetric_of_compactSpace).some
  let q' : S4 := (Ψ p' : S4)
  obtain ⟨W₀, hW₀o, hqW₀, hW₀cl⟩ := normal_exists_closure_subset (isClosed_singleton (x := q'))
    V'.isOpen (singleton_subset_iff.mpr (Ψ p').property)
  obtain ⟨χ, hχone, hχzero, hχrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘₄) (M := S4) (n := (⊤ : ℕ∞)) (isClosed_singleton (x := q'))
    (hqW₀.trans hW₀o.interior_eq.ge)
  have hχsupport : tsupport (χ : S4 → ℝ) ⊆ (V' : Set S4) := by
    apply (closure_mono ?_).trans hW₀cl
    intro x hx
    by_contra hxW
    exact hx (hχzero x hxW)
  obtain ⟨O₁, hO₁o, hqO₁, hO₁one⟩ := mem_nhdsSet_iff_exists.mp hχone
  let O : Set S4 := O₁ ∩ V'
  have hOV' : O ⊆ (V' : Set S4) := inter_subset_right
  have : SigmaCompactSpace V' := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘₄ V'.isOpen)
  let gN : SmoothRiemannianMetric 𝓘₄ S4 :=
    R.bumpExtendOpen V' gV' χ χ.contMDiff hχrange hχsupport
  have hagree : ∀ y : S4, ∀ hy : y ∈ O, ∀ v w : TangentSpace 𝓘₄ y,
      gN.inner y v w = gV'.inner ⟨y, hOV' hy⟩ v w := fun y hy v w =>
    bumpExtendOpen_eq_gU_on R V' gV' χ χ.contMDiff hχrange hχsupport O
      (fun z hz => hO₁one hz.1) hOV' y hy v w
  -- the open set where `Ψ` is isometric
  let W : Set U := Subtype.val '' (Ψ ⁻¹' (Subtype.val ⁻¹' O))
  have hWo : IsOpen W := by
    refine V.isOpenEmbedding'.isOpenMap _ ?_
    exact (hO₁o.inter V'.isOpen).preimage (continuous_subtype_val.comp Ψ.continuous)
  have hpW : p ∈ W := ⟨p', ⟨hqO₁ (mem_singleton q'), (Ψ p').property⟩, rfl⟩
  refine ⟨⟨gN, oN, V, V', Ψ, hpres, W, hWo, hpW, ?_, ?_⟩⟩
  · rintro x ⟨y, -, rfl⟩
    exact y.property
  · intro x hx v w
    obtain ⟨y, hy, hyx⟩ := hx
    have hxy : y = x := Subtype.ext hyx
    subst hxy
    have h1 := hagree (Ψ y) hy (mfderiv 𝓘₄ 𝓘₄ Ψ y v) (mfderiv 𝓘₄ 𝓘₄ Ψ y w)
    have h2 := Diffeomorph.pullbackMetricCross_inner gV' Ψ y v w
    rw [hgV'] at h2
    show gN.inner (Ψ y) _ _ = _
    rw [h1]
    exact h2.symm

end Model

end EllReg

end IndexTheory

end
