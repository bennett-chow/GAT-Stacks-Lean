/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison functions over the prescribed target labels.
-/
import LiftedCoverPoles
import LiftPoleTransfer
import TwoResolutionTrace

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
    [T2Space V]

open DifferentialGeometry.DifferentialForm (pullback)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 2900000 in
-- Compare the two ambient covers on the inverse image of the selected target open.
/-- Construct all the short-time comparison functions on the target labels
from the projective resolution and the class identity on the outgoing model. -/
theorem projective_label_poles {R X Y : Scheme.{0}}
    [IsIntegral R] [IsIntegral Y]
    (p : R ⟶ X) (r : X ⟶ Y)
    (sR : R ⟶ Sℂ) (sX : X ⟶ Sℂ) (s : Y ⟶ Sℂ)
    (hp : p ≫ sX = sR) (hr : r ≫ s = sX)
    {a m n : ℕ} (iR : R ⟶ Proj (grading a))
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion iR] [IsClosedImmersion i] [IsClosedImmersion j]
    (hiR : iR ≫ projectiveBase a = sR)
    (hi : i ≫ projectiveBase m = sX) (hj : j ≫ projectiveBase n = s)
    (O : Y.Opens) [Nonempty O] [IsIso (r ∣_ O)] [IsIso ((p ≫ r) ∣_ O)] :
    letI := ordinaryTopology sR
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ O}
    ∀ [ChartedSpace E (OverPoint sR)] [IsManifold IC ∞ (OverPoint sR)]
      [ChartedSpace E S] [IsManifold IC ∞ S] [ConnectedSpace S],
    nativeDiscPointCompatible a iR E (fun z : OverPoint sR => z.val) →
    nativeDiscPointCompatible n j E (fun x : S => x.val.val) →
    ∀ (lab : V → OverPoint sX), Continuous lab → ∀ k : S → V,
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
    ∀ {T : ℝ}, 0 < T →
    ∀ (hf : Topology.IsClosedEmbedding f),
    (let H := ambientDdc (F := E) Subtype.val f hf (Subtype.val ∘ lab)
     H.mkQ B₀ = H.mkQ A₀ + T • H.mkQ χ) →
    ∀ hk : ContMDiff IC IC ∞ k,
    let ck := SchwarzPotential.contMDiff_real_of_complex hk
    ComparisonPoles T (pullback k ck A₀) (pullback k ck χ) := by
  let := ordinaryTopology sR
  let := ordinaryTopology sX
  let := ordinaryTopology s
  let : T2Space (OverPoint sR) := ordinary_projective_hausdorff sR iR hiR
  let : T2Space (OverPoint s) := ordinary_projective_hausdorff s j hj
  let q := complexPointMap sR sX p hp
  intro rC S _ _ _ _ _ hR hS lab cl k mark f g hX hY ι κ P Q A₀ B₀ χ ha hb
    T hT hf hclass hk ck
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
  have cq : Continuous q := ordinary_projective_morphism sR sX p hp iR i hiR hi
  have cr : Continuous rC := ordinary_projective_morphism sX s r hr i j hi hj
  let Z := fun y : OverPoint sR => y.val
  have hq (y : OverPoint sR) : (q y).val = Z y ≫ p := rfl
  have hcomp (y : OverPoint sR) : (rC (q y)).val = Z y ≫ p ≫ r := by
    change (Z y ≫ p) ≫ r = _
    rw [Category.assoc]
  have : ConnectedSpace Ω := c.symm.surjective.connectedSpace c.symm.continuous
  obtain ⟨B, hB, _, poles⟩ := resolution_open_pole sX p i hi Z hR.1 f hX q hq cq Q
  obtain ⟨ℓ, hkℓ, hn, hpole⟩ := poles (r ⁻¹ᵁ O) Ω hΩ inferInstance
  have hc' := hk.comp c.contMDiff
  have hpol := lifted_cover_poles Ω (k ∘ c) hc' Subtype.val f hf
    (rC ∘ q) q (rC ∘ lab) lab (cr.comp cq) cq (cr.comp cl) cl
    (fun _ _ hz => ambient_holomorphic s (p ≫ r) j hj g hY Z hR.1 (rC ∘ q)
      hcomp (cr.comp cq) hz)
    (fun _ _ hz => ambient_holomorphic sX p i hi f hX Z hR.1 q hq cq hz)
    (fun x => congrArg rC (hc x)) hc ha hb hB hT hclass ℓ hkℓ hn hpole
  exact lift_pole_transfer c.symm (k ∘ c) hc' k hk
    (fun x => congrArg k (c.apply_symm_apply x)) hpol

end MMPCheck.Projective
end
