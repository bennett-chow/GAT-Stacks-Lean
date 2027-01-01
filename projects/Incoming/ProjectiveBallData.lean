/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ProjectiveBallInputs
import LiftedRestartSobolev
import TwoOpenVolume

/-! # Geometric ball estimates over the original projective labels -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian FCapacityCanonicalApproximation
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
open DifferentialGeometry.DifferentialForm (pullback)

variable [Nontrivial E] (W V N : Type)
    [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W] [T2Space W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V]
    [SigmaCompactSpace V] [ConnectedSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N] [T2Space N]
    [SigmaCompactSpace N]

set_option maxHeartbeats 4000000 in
-- The common labels depend on the scheme open. Each lifted metric and
-- each restricted Borel measure keeps its own manifold instances.
/-- Use the projective pole and both endpoint covers on the outgoing
resolution. The higher density comes from the incoming resolution. -/
theorem projective_ball_data : ProjectiveBallData (E := E) W V N := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  intro R X Y _ _ p r sR sX s hp hr a m n iR i j _ _ _ hiR hi hj O _ _ _
  let := ordinaryTopology sR
  let := ordinaryTopology sX
  let := ordinaryTopology s
  let : MeasurableSpace (OverPoint s) := borel _
  let : T2Space (OverPoint sR) := ordinary_projective_hausdorff sR iR hiR
  let : T2Space (OverPoint s) := ordinary_projective_hausdorff s j hj
  let q := complexPointMap sR sX p hp
  intro rC S _ _ _ _ _ hR hS H hH lab cl k mark hk hpr f g hX hY ι κ P Q A₀ B₀ χ ha hb
    T L hT hL hf hclass μ φ metric sol hK U hU trace π cπ Bminus hminus i₀ hi₀ emb β kβ
    repr θ push h m₀ hm pm higher D _ d commute
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  intro γ hγ a₀ h₀ ν finite major
  have : CompactSpace (OverPoint sR) := (ordinary_compact_embedding sR a iR hiR).1
  have : IsProper (projectiveBase m) := (native_disc_marking_pointgrading m).2.2.2.2.1
  have : IsProper sX := by rw [← hi]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : LocallyOfFiniteType sR := embedding_finite_type sR ⟨a, iR, inferInstance, hiR⟩
  have : ConnectedSpace (OverPoint sR) := ordinary_connected_finite_type sR
  obtain ⟨Ω, hΩ, c, hc, hc'⟩ :=
    resolution_label_open p r sR sX s hp hr iR j hiR hj O hR hS lab k mark
  have cq : Continuous q := ordinary_projective_morphism sR sX p hp iR i hiR hi
  have cr : Continuous rC := ordinary_projective_morphism sX s r hr i j hi hj
  let Z := fun y : OverPoint sR => y.val
  have hq (y : OverPoint sR) : (q y).val = Z y ≫ p := rfl
  have hcomp (y : OverPoint sR) : (rC (q y)).val = Z y ≫ p ≫ r := by
    change (Z y ≫ p) ≫ r = _
    rw [Category.assoc]
  have : ConnectedSpace Ω := c.symm.surjective.connectedSpace c.symm.continuous
  obtain ⟨hσ, _, hnull⟩ := resolution_full Z hR.1 (p ⁻¹ᵁ (r ⁻¹ᵁ O)) Ω hΩ inferInstance
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  obtain ⟨B, hB, sb, poles⟩ := resolution_open_pole sX p i hi Z hR.1 f hX q hq cq Q
  obtain ⟨ℓ, hkℓ, hn, hpole⟩ := poles (r ⁻¹ᵁ O) Ω hΩ inferInstance
  obtain ⟨A, ⟨hA, sa⟩, _⟩ := pulled_cover P (cr.comp cq)
    (fun _ _ hz => ambient_holomorphic s (p ≫ r) j hj g hY Z hR.1 (rC ∘ q)
      hcomp (cr.comp cq) hz)
  obtain ⟨g', hg', _, dist, _⟩ := resolution_positive c k hk hpr sol
  let e := c.trans d.symm
  let b : Ω ≃ₘ⟮II, II⟯ D := ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
    SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  have changeLabel (x : Ω) : d (b x) = c x := d.apply_symm_apply (c x)
  have compat (x : Ω) : (π ∘ i₀) (b x).val = (rC ∘ q) x.val :=
    (commute _).trans ((congrArg Subtype.val (changeLabel x)).trans (hc' x).symm)
  have forward := SchwarzPotential.contMDiff_real_of_complex (hk.1.comp d.contMDiff)
  obtain ⟨pos, trans⟩ := two_open_volume (E := E) N (OverPoint sR) P π (rC ∘ q) cπ
    (cr.comp cq) Bminus A hminus hA i₀ hi₀ (π ∘ i₀) emb (fun _ => rfl) kβ repr θ push
    h m₀ hm pm higher D Ω b e.contMDiff compat H hH
  have dom := trans (k ∘ d) (k ∘ c) forward (fun x => congrArg k (changeLabel x))
    metric γ g' hγ hg' a₀ h₀ finite major
  have full : ∀ᵐ x ∂riemannianVolumeMeasure II (OverPoint sR) H, x ∈ Ω := hnull H
  have sob := lifted_restart_sobolev H hH Ω inferInstance full (k ∘ c)
    (hk.1.comp c.contMDiff) Subtype.val f hf (rC ∘ q) q (rC ∘ lab) lab
    (cr.comp cq) cq (cr.comp cl) cl
    (fun _ _ hz => ambient_holomorphic sX p i hi f hX Z hR.1 q hq cq hz)
    (fun x => congrArg rC (hc x)) hc ha hb A B hA hB sa sb pos hT hL hclass
    ℓ hkℓ hn hpole sol hK U hU (by
      obtain ⟨ε, hε, he⟩ := trace
      refine ⟨ε, hε, ?_⟩
      filter_upwards [he] with t ht
      intro x
      have ex : rC (q x.val) = (c x).val := hc' x
      simpa only [Function.comp_apply, ex] using ht (c x)) g' hg' dom
  obtain ⟨_, _, _, _, _, _, _, _, fin, bound⟩ := dom
  exact ⟨Ω, inferInstance, hσ, c, c.continuous, c.surjective, g',
    fun t x y => congrArg ENNReal.toReal (dist t x y).symm, ⟨_, fin, bound⟩, sob⟩

end MMPCheck.Projective
end
