/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two resolutions for the prescribed restart.
-/
import ProjectiveOpenTrace
import ResolutionLabelOpen
import ProjectiveHausdorff
import ConnectedSource

/-! # A uniform estimate on the labels from the normalized resolution trace

Both resolution maps are isomorphisms above the chosen labels. Identify
the two open sets through the labels before transferring the prescribed
trace. The scalar representative on the second resolution is tested
only where its projection is the given regular point.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 3000000 in
-- Both projective resolution atlases, point maps and the scalar volume occur together.
/-- The two resolutions may differ. Use the exact normalized trace of
the prescribed solution in smooth volume on the second resolution.
The resulting bound concerns all points of the common target open. -/
theorem two_resolution_trace {R R' X Y : Scheme.{0}}
    [IsIntegral R] [IsIntegral R'] [IsIntegral Y]
    (p : R ⟶ X) (p' : R' ⟶ X) (r : X ⟶ Y)
    (sR : R ⟶ Sℂ) (sN : R' ⟶ Sℂ) (sX : X ⟶ Sℂ) (s : Y ⟶ Sℂ)
    (hp : p ≫ sX = sR) (hp' : p' ≫ sX = sN) (hr : r ≫ s = sX)
    {a b m n : ℕ} (iR : R ⟶ Proj (grading a)) (iN : R' ⟶ Proj (grading b))
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion iR] [IsClosedImmersion iN] [IsClosedImmersion i] [IsClosedImmersion j]
    (hiR : iR ≫ projectiveBase a = sR) (hiN : iN ≫ projectiveBase b = sN)
    (hi : i ≫ projectiveBase m = sX) (hj : j ≫ projectiveBase n = s)
    (O : Y.Opens) [Nonempty O] [IsIso (r ∣_ O)] [IsIso ((p ≫ r) ∣_ O)] [IsIso ((p' ≫ r) ∣_ O)] :
    letI := ordinaryTopology sR
    letI := ordinaryTopology sN
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    letI : MeasurableSpace (OverPoint sN) := borel _
    letI : BorelSpace (OverPoint sN) := ⟨rfl⟩
    letI : T2Space (OverPoint sN) := ordinary_projective_hausdorff sN iN hiN
    letI : CompactSpace (OverPoint sN) := (ordinary_compact_embedding sN b iN hiN).1
    let q' := complexPointMap sN sX p' hp'
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ O}
    ∀ [ChartedSpace E (OverPoint sR)] [IsManifold IC ∞ (OverPoint sR)]
      [ChartedSpace E (OverPoint sN)] [IsManifold IC ∞ (OverPoint sN)]
      [ChartedSpace E S] [IsManifold IC ∞ S] [ConnectedSpace S],
    nativeDiscPointCompatible a iR E (fun z : OverPoint sR => z.val) →
    nativeDiscPointCompatible b iN E (fun z : OverPoint sN => z.val) →
    nativeDiscPointCompatible n j E (fun x : S => x.val.val) →
    ∀ h : SmoothRiemannianMetric II (OverPoint sR), CanonicalKahlerPotential.IsKahler h →
    ∀ (lab : V → OverPoint sX), Continuous lab → ∀ k : S → V,
    nativeDiscPointForward E k → nativeDiscPrincipalRange E (range k) →
    (∀ x, rC (lab (k x)) = x.val) →
    ∀ (f : OverPoint sX → Projectivization ℂ (Fin (m + 1) → ℂ)),
    ∀ (g : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ)),
    (∀ (y : OverPoint sX) (b : MvPolynomial (Fin (m + 1)) ℂ), b.IsHomogeneous 1 →
      (b ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep b = 0)) →
    (∀ (y : OverPoint s) (b : MvPolynomial (Fin (n + 1)) ℂ), b.IsHomogeneous 1 →
      (b ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (g y).rep b = 0)) →
    ∀ {ι κ : Type*} {P : KahlerCover (fun y => (g y).rep) ι}
      {Q : KahlerCover (fun x => (f x).rep) κ} {A₀ B₀ χ : Form E V 2},
    ModelsCover P (rC ∘ lab) A₀ → ModelsCover Q lab B₀ →
    ∀ {T L : ℝ}, 0 < T → T < L →
    ∀ (hf : Topology.IsClosedEmbedding f),
    (let H := ambientDdc (F := E) Subtype.val f hf (Subtype.val ∘ lab)
     H.mkQ B₀ = H.mkQ A₀ + T • H.mkQ χ) →
    ∀ {μ : Measure V} {φ : ℝ → C^∞⟮II, V; ℝ⟯} {metric : ℝ → SmoothRiemannianMetric II V},
    PositiveSolution L A₀ χ μ φ metric →
    ∀ {U : OverPoint s → ℝ}, Continuous U →
    ∀ (h₀ : SmoothRiemannianMetric II (OverPoint sN)) {G : ℝ → OverPoint sN → ℝ},
    (∀ t ∈ Ioo 0 T, ∀ (x : S) (z : OverPoint sN), q' z = lab (k x) → φ t (k x) = G t z) →
    Tendsto (fun t => eLpNorm (G t - U ∘ rC ∘ q') 1
      (riemannianVolumeMeasure II (OverPoint sN) h₀)) (𝓝[>] 0) (𝓝 0) →
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : S, |φ t (k x) - U x.val| ≤ ε t := by
  let := ordinaryTopology sR
  let := ordinaryTopology sN
  let := ordinaryTopology sX
  let := ordinaryTopology s
  let : MeasurableSpace (OverPoint sN) := borel _
  let : BorelSpace (OverPoint sN) := ⟨rfl⟩
  let : T2Space (OverPoint sN) := ordinary_projective_hausdorff sN iN hiN
  let : CompactSpace (OverPoint sN) := (ordinary_compact_embedding sN b iN hiN).1
  let : T2Space (OverPoint sR) := ordinary_projective_hausdorff sR iR hiR
  let : T2Space (OverPoint s) := ordinary_projective_hausdorff s j hj
  let q := complexPointMap sR sX p hp
  intro q' rC S _ _ _ _ _ _ _ hR hN hS h hh lab cl k hk hpr mark
    f g hX hY ι κ P Q A₀ B₀ χ ha hb T L hT ht hf hclass μ φ metric sol U hU h₀ G he trace
  have : CompactSpace (OverPoint sR) := (ordinary_compact_embedding sR a iR hiR).1
  have : IsProper (projectiveBase m) := (native_disc_marking_pointgrading m).2.2.2.2.1
  have : IsProper sX := by rw [← hi]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : LocallyOfFiniteType sR := embedding_finite_type sR ⟨a, iR, inferInstance, hiR⟩
  have : ConnectedSpace (OverPoint sR) := ordinary_connected_finite_type sR
  obtain ⟨Ω, hΩ, c, hc, _⟩ :=
    resolution_label_open p r sR sX s hp hr iR j hiR hj O hR hS lab k mark
  obtain ⟨D, _, d, hd, _⟩ :=
    resolution_label_open p' r sN sX s hp' hr iN j hiN hj O hN hS lab k mark
  let e := c.trans d.symm
  have eq (x : Ω) : q' (e x).val = lab (k (c x)) := by
    have h1 : d (e x) = c x := d.apply_symm_apply (c x)
    exact (hd (e x)).symm.trans (congrArg (lab ∘ k) h1)
  have eq₀ (x : Ω) : U (rC (q x.val)) = (U ∘ rC ∘ q') (e x).val :=
    congrArg (U ∘ rC) ((hc x).symm.trans (eq x).symm)
  have cq : Continuous q := ordinary_projective_morphism sR sX p hp iR i hiR hi
  obtain ⟨ε, hε, bound⟩ :=
    projective_open_trace p r sX s hr i j hi hj (fun z : OverPoint sR => z.val) hR.1
      h hh (r ⁻¹ᵁ O) Ω hΩ c k hk hpr q (fun _ => rfl) cq lab cl hc f g hX hY ha hb
      hT ht hf hclass sol hU h₀ D e (fun t htx x => he t htx _ _ (eq x)) eq₀ trace
  refine ⟨ε, hε, ?_⟩
  filter_upwards [bound] with t hbound
  intro x
  rw [← mark x]
  exact hbound x

end MMPCheck.Projective
end
