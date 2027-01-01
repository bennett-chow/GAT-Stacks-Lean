/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicPathLifting
import RicciFlow.Geometry.Exponential.IntrinsicRadialLength
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
import Mathlib.Topology.Homotopy.Lifting

/-! # Actual radial local deck maps

Lifting radial paths from an actual exponential preimage of the base point
constructs a smooth local deck map on the entire ball allowed by the radial
length budget. Joint continuity follows from Mathlib's theorem for separated
local homeomorphisms; no covering property is assumed. The map outside its
stated ball has no asserted regularity or geometric meaning.
-/

noncomputable section
open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Radial lines in the model project to the actual intrinsic geodesic with
the corresponding launch vector, for every real time. -/
theorem intrinsicFramedExp_smul
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) (x : E) (t : ℝ) :
    intrinsicFramedExp g hEnorm p (t • x) =
      intrinsicGeodesic g hEnorm p (normalFrame g p x) t := by
  calc
    _ = expMapIntrinsic g hEnorm p (normalFrame g p (t • x)) :=
      intrinsicFrame_apply g hEnorm p (t • x)
    _ = intrinsicGeodesic g hEnorm p (t • normalFrame g p x) 1 :=
      congrArg (fun v => intrinsicGeodesic g hEnorm p v 1) ((normalFrame g p).map_smul t x)
    _ = _ := intrinsicGeodesic_smul g hEnorm p (normalFrame g p x) t

/-- Every actual short loop endpoint determines a smooth local deck map on
the ball of remaining radial budget. The map preserves the exponential
projection, sends zero to the given endpoint, and has the exact radial bound. -/
theorem exists_intrinsic_radial_deck_map
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    {a : E} (ha : ‖a‖ < R) (hpa : intrinsicFramedExp g hEnorm p a = p) :
    ∃ D : E → E, D 0 = a ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ D (Metric.ball (0 : E) (R - ‖a‖)) ∧
      ∀ x ∈ Metric.ball (0 : E) (R - ‖a‖),
        intrinsicFramedExp g hEnorm p (D x) = intrinsicFramedExp g hEnorm p x ∧
        ‖D x‖ ≤ ‖a‖ + ‖x‖ := by
  classical
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  let F := intrinsicFramedExp g hEnorm p
  let A : Opens E := ⟨Metric.ball 0 (R - ‖a‖), Metric.isOpen_ball⟩
  let U : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let α (x : A) (t : ℝ) := F (t • (x : E))
  have hα (x : A) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (α x) :=
    (intrinsicFrame_smooth g hEnorm p).comp (contMDiff_id.smul contMDiff_const)
  have hlen (x : A) : Manifold.pathELength I (α x) 0 1 = ENNReal.ofReal ‖(x : E)‖ := by
    have heq : α x = intrinsicGeodesic g hEnorm p (normalFrame g p x) :=
      funext (intrinsicFramedExp_smul g hEnorm p x)
    rw [heq]
    simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using!
      pathELength_intrinsicRadial g hEnorm p (x : E) 0 1
  have hex (x : A) : ∃ η : ℝ → E, isLiftOn F (α x) U a 0 1 η ∧
      ‖η 1‖ ≤ ‖a‖ + ‖(x : E)‖ := by
    have hx : ‖(x : E)‖ < R - ‖a‖ := by
      have hh : dist (x : E) 0 < R - ‖a‖ := x.property
      simpa only [dist_zero_right] using hh
    obtain ⟨η, hη, _, hb⟩ := exists_isLiftOn_intrinsicFramedExp g hEnorm p zero_le_one
      ((hα x).of_le (by simp)).contMDiffOn
      (show F a = α x 0 by simpa only [α, zero_smul, F, intrinsicFrame_zero] using hpa)
      (show Manifold.pathELength I (α x) 0 1 < ENNReal.ofReal (R - ‖a‖) by
        rw [hlen]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr hx) hloc
    refine ⟨η, hη, ?_⟩
    have h := hb 1 (right_mem_Icc.mpr zero_le_one)
    rwa [hlen, ENNReal.toReal_ofReal (norm_nonneg _)] at h
  choose η hη hb using hex
  let β : unitInterval × A → U := fun tx => ⟨η tx.2 tx.1, (hη tx.2).mapsTo tx.1.property⟩
  let fU : U → M := fun z => F z
  let f : C(unitInterval × A, M) := ⟨fun tx => α tx.2 tx.1,
    (intrinsicFrame_smooth g hEnorm p).continuous.comp (by fun_prop)⟩
  have hhomeo : IsLocalHomeomorph fU :=
    (isLocalDiffeomorph_restrict_open U hloc).isLocalHomeomorph
  have hβ : Continuous β := by
    apply hhomeo.continuous_lift (T2Space.isSeparatedMap fU) f
    · funext tx
      exact ((hη tx.2).2.2 tx.1 tx.1.property).2
    · have heq : (fun x : A => β (0, x)) = fun _ =>
          (⟨a, show a ∈ U from (by simpa [U, Metric.mem_ball, dist_zero_right] using ha)⟩ : U) := by
        funext x
        exact Subtype.ext (hη x).2.1
      rw [heq]
      exact continuous_const
    · intro x
      exact ((hη x).continuousOn.domRestrict).subtype_mk _
  let D : E → E := fun x => if hx : x ∈ A then η ⟨x, hx⟩ 1 else a
  have hd (x : A) : D x = η x 1 := by simp only [D, dite_eq_left x.property]
  have hDc : ContinuousOn D A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := continuous_subtype_val.comp (hβ.comp (Continuous.prodMk_right (1 : unitInterval)))
    exact hc.congr (fun x => (hd x).symm)
  have hbound (x : E) (hx : x ∈ A) : ‖D x‖ ≤ ‖a‖ + ‖x‖ := by
    rw [hd ⟨x, hx⟩]
    exact hb ⟨x, hx⟩
  have hFD (x : E) (hx : x ∈ A) : F (D x) = F x := by
    rw [hd ⟨x, hx⟩]
    simpa only [α, one_smul] using ((hη ⟨x, hx⟩).2.2 1 (right_mem_Icc.mpr zero_le_one)).2
  have h0A : (0 : E) ∈ A := Metric.mem_ball_self (sub_pos.mpr ha)
  have hD0 : D 0 = a := by
    have hconst : isLiftOn F (α ⟨0, h0A⟩) U a 0 1 (fun _ => a) := by
      refine ⟨continuousOn_const, rfl, fun t _ => ⟨?_, ?_⟩⟩
      · simpa [U, Metric.mem_ball, dist_zero_right] using ha
      · simpa only [α, smul_zero, F, intrinsicFrame_zero] using hpa
    exact (hd ⟨0, h0A⟩).trans ((hη ⟨0, h0A⟩).eqOn zero_le_one Metric.isOpen_ball
      hloc hconst (right_mem_Icc.mpr zero_le_one))
  refine ⟨D, hD0, ?_, fun x hx => ⟨hFD x hx, hbound x hx⟩⟩
  intro x
  have hx : ‖(x : E)‖ < R - ‖a‖ := by
    have hh : dist (x : E) 0 < R - ‖a‖ := x.property
    simpa only [dist_zero_right] using hh
  have hDx : D x ∈ U := by
    change D x ∈ Metric.ball (0 : E) R
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hbound x x.property]
  have hxR : (x : E) ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg a]
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (F ∘ D) x :=
    DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq
      (eventually_of_mem (A.isOpen.mem_nhds x.property) (fun y hy => hFD y hy)) (hloc ⟨x, hxR⟩)
  exact IsLocalDiffeomorphAt.of_comp_left (hloc ⟨D x, hDx⟩) hcomp
    ((hDc x x.property).continuousAt (A.isOpen.mem_nhds x.property))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
