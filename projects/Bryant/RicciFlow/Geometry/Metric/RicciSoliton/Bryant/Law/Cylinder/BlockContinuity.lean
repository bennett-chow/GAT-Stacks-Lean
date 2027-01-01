/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TranslationBlocks
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.InitialBounds
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm

/-! # Joint continuity of the components of a cylinder solution

The single tensor-bundle continuity hypothesis implies continuity of the trace
and of the squared norms used in the scalar maximum principle. Evaluation on
smooth vector fields and the finite-dimensional tensor norm give the result.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "g₃" => roundLinkMetric
local notation "LField" => Tensor0SField (I := I₃) (M := RoundLink) (n := ∞)
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)
local notation "LVec" => ContMDiffSection I₃ E₃ ∞ (TangentSpace I₃ : RoundLink → Type _)
local notation "PVec" => ContMDiffSection P (E₃ × ℝ) ∞ (TangentSpace P : Cyl → Type _)

private def JointSlots {k : ℕ} (J : Set ℝ) (Q : ℝ → LField k) : Prop :=
  ∀ V : Fin k → LVec, Continuous (fun p : J × RoundLink => Q p.1.val p.2 (fun j => V j p.2))

private theorem joint_slots_of_component {k : ℕ} {J : Set ℝ} {A : ℝ → PField 2}
    (hA : tensor0SFamilyContinuousOnSet (I := P) 2 J (fun t x => A t x))
    {Q : ℝ → LField k} {p : Fin 2 → Option (Fin k)}
    (hc : ∀ r ∈ J, IsCylinderComponent (A r) (Q r) p) :
    JointSlots J Q := by
  intro V
  let W (i : Fin 2) : PVec := match p i with
    | none => ⟨cylinderAxis, contMDiff_cylinderAxis⟩
    | some j => productVectorField (V j)
      (0 : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type _))
  let b (w : J × RoundLink) : Cyl := (w.2, 0)
  have hb : Continuous b := continuous_snd.prodMk continuous_const
  have h := hA.eval_continuous (τ := fun w : J × RoundLink => w.1.val) (b := b)
    (continuous_subtype_val.comp continuous_fst) (fun w => w.1.property) hb
    (v := fun i w => W i (b w)) (fun i => (W i).contMDiff.continuous.comp hb)
  exact h.congr fun w => by
    have hW : (fun i => W i (b w)) = cylinderSlots (b w) p (fun i => V i w.2) := by
      funext i
      cases hp : p i <;> simp only [W, hp, cylinderSlots, productVectorField_apply] <;> rfl
    rw [hW]
    exact hc _ w.1.property (b w) _

private theorem family_cont_of_joint_slots {k : ℕ} {J : Set ℝ} {Q : ℝ → LField k}
    (hQ : JointSlots J Q) : tensor0SFamilyContinuousOnSet (I := I₃) k J (fun t x => Q t x) := by
  classical
  let d := Module.finrank ℝ E₃
  let e (x : RoundLink) := trivializationAt E₃ (TangentSpace I₃ : RoundLink → Type _) x
  have frame (x : RoundLink) : ∃ V : Fin d → LVec, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ i,
      (e x).symmL ℝ y (chartModelBasis E₃ i) = V i y := by
    have hx : x ∈ (e x).baseSet := mem_baseSet_trivializationAt E₃ (TangentSpace I₃) x
    have hf := (e x).isLocalFrameOn_localFrame_baseSet I₃ (∞ : WithTop ℕ∞) (chartModelBasis E₃)
    obtain ⟨V, hV⟩ := hf.exists_contMDiffSection_eqOn_nhd (e x).open_baseSet hx
    refine ⟨V, {y | y ∈ (e x).baseSet ∧ ∀ i, V i y = (e x).localFrame (chartModelBasis E₃) i y},
      (by filter_upwards [(e x).open_baseSet.mem_nhds hx, hV] with y hy hVy; exact ⟨hy, hVy⟩), ?_⟩
    intro y hy i
    rw [hy.2 i, Bundle.Trivialization.localFrame_apply_of_mem_baseSet (hx := hy.1)]
    exact (e x).symmL_apply hy.1 _
  choose V N hN hV using frame
  apply tensor0SFamilyContinuousOnSet_of_chartComp _ N hN
  intro x idx
  apply (hQ (fun j => V x (idx j))).continuousOn.congr
  intro w hw
  apply congrArg (fun v => Q w.1.val w.2 v)
  funext j
  exact hV x w.2 hw (idx j)

private theorem norm_cont_of_joint_slots {k : ℕ} {J : Set ℝ} {Q : ℝ → LField k}
    (hQ : JointSlots J Q) :
    ContinuousOn (fun w : ℝ × RoundLink => normSq0S g₃ w.2 k (Q w.1 w.2)) (J ×ˢ univ) := by
  have hg : tensor0SFamilyContinuousOnSet (I := I₃) 2 J (fun _ x => metricTensorField g₃ x) :=
    (metricTensorField g₃).contMDiff.continuous.comp continuous_snd
  have h := continuous_normSq0S_family (fun _ => g₃) (fun t x => Q t x) hg
    (family_cont_of_joint_slots hQ)
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp (f := fun w : J ×ˢ (univ : Set RoundLink) =>
    ((⟨w.val.1, w.property.1⟩ : J), w.val.2))
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- Joint continuity of all four scalar functions needed for the maximum
principle and spectral argument follows from continuity of the raw solution in
the tensor bundle. -/
theorem cylinder_block_continuity {J : Set ℝ} {A : ℝ → PField 2}
    (hA : tensor0SFamilyContinuousOnSet (I := P) 2 J (fun t x => A t x))
    {H : ℝ → LField 2} {σ : ℝ → LField 1} {χ : ℝ → LField 0}
    (hor : ∀ r ∈ J, IsCylinderComponent (A r) (H r) horizontalSlots)
    (mix : ∀ r ∈ J, IsCylinderComponent (A r) (σ r) mixedSlots)
    (ax : ∀ r ∈ J, IsCylinderComponent (A r) (χ r) axialSlots) :
    ContinuousOn (fun p : ℝ × RoundLink => horizontalTrace (H p.1) p.2) (J ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 2 (horizontalTF (H p.1) p.2))
      (J ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 1 (σ p.1 p.2)) (J ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × RoundLink => normSq0S g₃ p.2 0 (χ p.1 p.2)) (J ×ˢ univ) := by
  have hH := joint_slots_of_component hA hor
  have hHn := norm_cont_of_joint_slots hH
  let g := metricTensorField g₃
  have hG : JointSlots J (fun r => H r - g) := by
    intro V
    exact (hH V).sub ((show ContMDiff I₃ 𝓘(ℝ) ∞ (fun x => g x (fun i => V i x)) from
      tensor0SField_eval_smooth_slots_contMDiffAt g V).continuous.comp continuous_snd)
  have hn := norm_cont_of_joint_slots hG
  have hφ : ContinuousOn (fun p : ℝ × RoundLink => horizontalTrace (H p.1) p.2) (J ×ˢ univ) := by
    apply (((hHn.sub hn).add (continuousOn_const (c := (3 : ℝ)))).div_const (6 : ℝ)).congr
    intro p _
    have hg : g p.2 = (1 : ℝ) • metricTensor0S g₃ p.2 := by
      rw [one_smul]
      apply tensor0SSpace_ext 2 p.2
      intro v
      exact (metricTensorField_apply g₃ p.2 v).trans (metricTensor0S_apply g₃ p.2 v).symm
    change horizontalTrace (H p.1) p.2 = (_ - normSq0S g₃ p.2 2 (H p.1 p.2 - g p.2) + 3) / 6
    rw [hg, normSq0S_sub_smul_metricTensor0S, finrank_euclideanSpace_fin]
    change 1 / 3 * metricTracePair0SAt g₃ (H p.1 p.2) = _
    push_cast
    ring
  refine ⟨hφ, ?_, norm_cont_of_joint_slots (joint_slots_of_component hA mix),
    norm_cont_of_joint_slots (joint_slots_of_component hA ax)⟩
  apply (hHn.sub ((continuousOn_const (c := (3 : ℝ))).mul (hφ.pow 2))).congr
  intro p _
  change normSq0S g₃ p.2 2 (horizontalTF (H p.1) p.2) =
    normSq0S g₃ p.2 2 (H p.1 p.2) - 3 * horizontalTrace (H p.1) p.2 ^ 2
  linarith only [round_horizontal_norm_decomposition (H p.1) p.2]

end BryantLaw
