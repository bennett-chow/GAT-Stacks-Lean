/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicPathLifting
import RicciFlow.Geometry.Exponential.IntrinsicRadialLength
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import Mathlib.Data.Set.Card

/-! # Actual intrinsic exponential fiber counts under short path transport

The compact closure of a source ball has discrete fibers. Short path lifting
constructs an injection into the enlarged endpoint fiber, since equal endpoints
force equal starting points by uniqueness. No covering or measurable selection
of a family of paths is assumed.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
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

/-- Every intrinsic exponential fiber inside a ball with a strict domain margin
is finite; the closed-ball compactness argument is part of the proof. -/
theorem finite_intrinsicFramedExp_fiber_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p q : M) {s R : ℝ} (hsR : s < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    {z : E | z ∈ Metric.ball (0 : E) s ∧ intrinsicFramedExp g hEnorm p z = q}.Finite := by
  let F := intrinsicFramedExp g hEnorm p
  have hcomp : IsCompact (Metric.closedBall (0 : E) s ∩ F ⁻¹' {q}) :=
    (isCompact_closedBall (0 : E) s).inter_right
      (isClosed_singleton.preimage (intrinsicFrame_smooth g hEnorm p).continuous)
  have hfin : (Metric.closedBall (0 : E) s ∩ F ⁻¹' {q}).Finite := by
    apply hcomp.finite
    apply (hloc.isLocalHomeomorphOn.mono (fun z hz =>
      (Metric.closedBall_subset_ball hsR) hz.1)).isDiscrete_of_image
    apply Set.Subsingleton.isDiscrete
    rintro x ⟨z, hz, rfl⟩ y ⟨w, hw, rfl⟩
    exact hz.2.trans hw.2.symm
  exact hfin.subset (fun z hz => ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩)

/-- Lifting one short path embeds the actual starting fiber in the enlarged
endpoint fiber. The embedding is realized by genuine lifts of that same path. -/
theorem exists_intrinsicFiberBall_embedding_of_path
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {γ : ℝ → M} {a b s L R : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hlen : Manifold.pathELength I γ a b ≤ ENNReal.ofReal L) (hsR : s + L ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    ∃ j : {z : E // z ∈ Metric.ball (0 : E) s ∧
        intrinsicFramedExp g hEnorm p z = γ a} ↪
      {z : E // z ∈ Metric.ball (0 : E) (s + L) ∧
        intrinsicFramedExp g hEnorm p z = γ b},
      ∀ x : {z : E // z ∈ Metric.ball (0 : E) s ∧
        intrinsicFramedExp g hEnorm p z = γ a}, ∃ η : ℝ → E,
        isLiftOn (intrinsicFramedExp g hEnorm p) γ (Metric.ball (0 : E) R) x a b η ∧
        η b = j x := by
  classical
  let F := intrinsicFramedExp g hEnorm p
  let S := {z : E | z ∈ Metric.ball (0 : E) s ∧ F z = γ a}
  let T := {z : E | z ∈ Metric.ball (0 : E) (s + L) ∧ F z = γ b}
  have hlenreal := ENNReal.toReal_le_of_le_ofReal hL hlen
  have hex (x : S) : ∃ η : ℝ → E,
      isLiftOn F γ (Metric.ball (0 : E) R) x a b η ∧ η b ∈ T := by
    have hx : ‖(x : E)‖ < s := by
      simpa only [Metric.mem_ball, dist_zero_right] using x.2.1
    have hLR : L < R - ‖(x : E)‖ := by linarith
    have hlen' : Manifold.pathELength I γ a b < ENNReal.ofReal (R - ‖(x : E)‖) :=
      hlen.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hLR)
    obtain ⟨η, hη, _, hrad⟩ :=
      exists_isLiftOn_intrinsicFramedExp g hEnorm p hab hγ x.2.2 hlen' hloc
    refine ⟨η, hη, ?_, (hη.2.2 b ⟨hab, le_rfl⟩).2⟩
    simp only [Metric.mem_ball, dist_zero_right]
    exact (hrad b ⟨hab, le_rfl⟩).trans_lt (by linarith)
  choose η hη hηT using hex
  let j : S ↪ T :=
    { toFun := fun x => ⟨η x b, hηT x⟩
      inj' := by
        intro x y hxy
        have heq := isLiftOn.eqOn_of_eq Metric.isOpen_ball hloc
          (hη x) (hη y) ⟨hab, le_rfl⟩ (congrArg Subtype.val hxy)
        apply Subtype.ext
        simpa only [(hη x).2.1, (hη y).2.1] using heq ⟨le_rfl, hab⟩ }
  exact ⟨j, fun x => ⟨η x, hη x, rfl⟩⟩

/-- The actual fiber count increases by at most the short path's length margin
when comparing its endpoints. This needs no covering-degree hypothesis. -/
theorem encard_intrinsicFramedExp_fiber_ball_le_of_path
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {γ : ℝ → M} {a b s L R : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hlen : Manifold.pathELength I γ a b ≤ ENNReal.ofReal L) (hsR : s + L ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    {z : E | z ∈ Metric.ball (0 : E) s ∧ intrinsicFramedExp g hEnorm p z = γ a}.encard ≤
      {z : E | z ∈ Metric.ball (0 : E) (s + L) ∧
        intrinsicFramedExp g hEnorm p z = γ b}.encard := by
  obtain ⟨j, _⟩ := exists_intrinsicFiberBall_embedding_of_path
    g hEnorm p hab hL hγ hlen hsR hloc
  exact j.encard_le

/-- An actual intrinsic-distance bound supplies the short path; no family of
chosen geodesics is part of the data. Finite distance also covers disconnected bases. -/
theorem encard_intrinsicFramedExp_fiber_ball_le_of_riemannianEDist_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p q r : M) {s L R : ℝ} (hL : 0 ≤ L)
    (hdist : Manifold.riemannianEDist I q r ≤ ENNReal.ofReal L) (hsR : s + L ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    {z : E | z ∈ Metric.ball (0 : E) s ∧ intrinsicFramedExp g hEnorm p z = q}.encard ≤
      {z : E | z ∈ Metric.ball (0 : E) (s + L) ∧
        intrinsicFramedExp g hEnorm p z = r}.encard := by
  have hfin : Manifold.riemannianEDist I q r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
  obtain ⟨v, hv, hvn⟩ := Exponential.minExp_of_ne_top g hEnorm q r hfin
  let z : E := (normalFrame g q).symm v
  have hzv : normalFrame g q z = v := (normalFrame g q).apply_symm_apply v
  have hzn : ‖z‖ = (Manifold.riemannianEDist I q r).toReal := by
    rw [← normalFrame_sqrt g q z, hzv]
    exact hvn
  let γ := Exponential.intrinsicGeodesic g hEnorm q (normalFrame g q z)
  have ha : γ 0 = q := Exponential.intrinsicGeodesic_zero g hEnorm q _
  have hb : γ 1 = r := by
    change Exponential.intrinsicGeodesic g hEnorm q (normalFrame g q z) 1 = r
    rw [hzv, ← Exponential.expMapIntrinsic_def]
    exact hv
  have hlen : Manifold.pathELength I γ 0 1 = Manifold.riemannianEDist I q r := by
    rw [pathELength_intrinsicRadial, hzn]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_toReal hfin]
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc (0 : ℝ) 1) :=
    (Exponential.intrinsicGeodesic_contMDiffOn g hEnorm q _).mono (subset_univ _)
  simpa only [ha, hb] using encard_intrinsicFramedExp_fiber_ball_le_of_path
    g hEnorm p zero_le_one hL hγ (hlen.trans_le hdist) hsR hloc

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
