/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckRelabel.Transport
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform

/-! Relabel a full original marked spherical shell by a conjugate orthogonal action. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone HarmonicRadius
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {Q D : RoundSphereQuotient V 3}

set_option maxHeartbeats 1600000 in
-- The chain rule compares derivatives of composed dependent bundle maps in two models.
/-- Conjugation preserves the intrinsic metric error, forward and inverse radius markings,
and both uniform Cartesian jet bounds even at the ends of the closed observation band. -/
theorem IsMarkedC1RoundShellApproximation.of_conjugate {a b ε : ℝ} (ha : 0 < a)
    {P : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞}
    (hP : IsMarkedC1RoundShellApproximation D g p a b ε P) (O : V ≃ₗᵢ[ℝ] V)
    (hconj : Q.ρ.range.map (MulAut.conj O).toMonoidHom = D.ρ.range) :
    ∃ E, E.target = P.target ∧ IsMarkedC1RoundShellApproximation Q g p a b ε E := by
  obtain ⟨f,hmet,hf⟩ := exists_round_isometry_of_conjugate Q D O hconj
  let B := (Diffeomorph.refl 𝓘(ℝ) positiveRadius ∞).prodCongr f
  let E := B.toPartialDiffeomorph.trans P
  have ht : E.target = P.target := by
    change P.target ∩ P.symm ⁻¹' (univ : Set (positiveRadius × D.Q)) = _
    simp
  have hcover (x : V) (hx : x ≠ 0) : B (roundShellCover Q x) = roundShellCover D (O x) := by
    let A := roundPolarFour (Diffeomorph.refl (𝓡 3) S ∞)
    obtain ⟨⟨t,u⟩,hh⟩ := A.surjective (⟨x,hx⟩ : puncturedFourSpace)
    have hr : t.val • u.val = x := congrArg Subtype.val hh
    have ho : O (t.val • u.val) = t.val • (sphereDiffeo (n := 3) O u).val := O.map_smul _ _
    rw [← hr,ho,roundShellCover_smul_of_direction,roundShellCover_smul_of_direction]
    exact Prod.ext rfl (hf u)
  have hm (z : positiveRadius × Q.Q) (v w : TangentSpace J z) :
      (smoothConeMetric D.gQuot).inner (B z) (mfderiv J J B z v) (mfderiv J J B z w) =
        (smoothConeMetric Q.gQuot).inner z v w := by
    have hd (t : TangentSpace J z) : mfderiv J J B z t =
        (t.1,mfderiv (𝓡 3) (𝓡 3) f z.2 t.2) := by
      change mfderiv J J (Prod.map id f) z t = _
      rw [mfderiv_prodMap mdifferentiableAt_id (f.mdifferentiable (by simp) _),mfderiv_id]
      rfl
    rw [smoothConeMetric_inner,smoothConeMetric_inner,hd,hd]
    change v.1*w.1 + z.1.val^2 * D.gQuot.inner (f z.2) _ _ = _
    have hh := congrArg (fun h : SmoothRiemannianMetric (𝓡 3) Q.Q => h.inner z.2 v.2 w.2) hmet
    exact congrArg (v.1*w.1 + z.1.val^2 * ·)
      ((Diffeomorph.pullbackMetricCross_inner D.gQuot f z.2 v.2 w.2).symm.trans hh)
  refine ⟨E,ht,⟨⟨fun z hz => ⟨mem_univ _,hP.source hz⟩,?_,fun z hz => hP.forward (B z) hz,?_⟩,
    ?_⟩⟩
  · intro z hz v w
    have hd := mfderiv_comp (f := (B : _ → _)) (g := (P : _ → _)) z
      (P.mdifferentiableAt (by simp) hz.2) (B.contMDiff.mdifferentiableAt (by simp))
    have hh := hP.metric (B z) hz.2 (mfderiv J J B z v) (mfderiv J J B z w)
    rw [hm,hm,hm] at hh
    change |g.inner (P (B z)) (mfderiv J (𝓡 4) (P ∘ B) z v)
      (mfderiv J (𝓡 4) (P ∘ B) z w) - _| ≤ _
    rw [hd]
    exact hh
  · intro x hx hx'
    obtain ⟨hz,hd⟩ := hP.capture x hx hx'
    exact ⟨ht ▸ hz,hd⟩
  · intro x hx hx'
    have hn : x ≠ 0 := norm_pos_iff.mp (ha.trans_le hx)
    let y := O x
    have hyn : y ∈ puncturedFourSpace := norm_pos_iff.mp (by simpa [y] using ha.trans_le hx)
    have hsrc : roundShellCover D y ∈ P.source := by
      apply hP.source
      change a ≤ (roundShellCover D y).1.val ∧ (roundShellCover D y).1.val ≤ b
      rw [roundShellCover_radius D _ hyn]
      simpa [y] using And.intro hx hx'
    let U := (puncturedFourSpace : Set V) ∩ (roundShellCover D ⁻¹' P.source)
    have hU : IsOpen U := (roundShellCover_smooth D).continuousOn.isOpen_inter_preimage
      puncturedFourSpace.isOpen P.open_source
    have hs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (P ∘ roundShellCover D) U :=
      P.contMDiffOn.comp ((roundShellCover_smooth D).mono inter_subset_left) (fun _ hz => hz.2)
    have hj := norm_pullback_jets_of_rotation (f := E ∘ roundShellCover Q) g O hU
      (show O x ∈ U from ⟨hyn,hsrc⟩) hs (by
        filter_upwards [puncturedFourSpace.isOpen.mem_nhds (show x ∈ puncturedFourSpace from hn)]
          with z hz
        exact congrArg P (hcover z hz).symm)
    rw [hj.1,hj.2]
    exact hP.cartesian (O x) (by rwa [O.norm_map]) (by rwa [O.norm_map])

end DifferentialGeometry.FourManifold
