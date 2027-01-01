import Continuation.DeterminantCurvature.Chart.CovariantDerivative
import Continuation.DeterminantCurvature.Curvature.Sections
import Continuation.DeterminantCurvature.Curvature.SectionExtension

/-! Selected original chart-curvature slice. See the project notes and provenance.json. -/

open Bundle Filter Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
noncomputable section
open DifferentialGeometry.Geometry.Curvature
section VariableCommutator
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiating a local covariant derivative in a varying direction adds
the covariant derivative in the derivative of that direction. -/
private theorem frame_fderiv_connectionFormCovDeriv_variable
    {B : V → V →L[ℝ] W →L[ℝ] W} {s : V → W} {Y : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (hY : DifferentiableAt ℝ Y x) (X : V) :
    fderiv ℝ (fun y => connectionFormCovDeriv B s (Y y) y) x X =
      fderiv ℝ (connectionFormCovDeriv B s (Y x)) x X +
        connectionFormCovDeriv B s (fderiv ℝ Y x X) x := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hvar := (hds.hasFDerivAt.clm_apply hY.hasFDerivAt).fun_add
    ((hB.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply
      (hs.differentiableAt (by norm_num)).hasFDerivAt)
  have hc := (hds.hasFDerivAt.clm_apply (hasFDerivAt_const (Y x) x)).fun_add
    ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const (Y x) x)).clm_apply
      (hs.differentiableAt (by norm_num)).hasFDerivAt)
  rw [show (fun y => connectionFormCovDeriv B s (Y y) y) =
    (fun y => fderiv ℝ s y (Y y) + B y (Y y) (s y)) from rfl, hvar.fderiv]
  rw [show connectionFormCovDeriv B s (Y x) =
    (fun y => fderiv ℝ s y (Y x) + B y (Y x) (s y)) from rfl, hc.fderiv]
  simp only [connectionFormCovDeriv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  abel

/-- The actual curvature commutator for variable directions includes their
coordinate Lie bracket. No torsion or metric condition is used here. -/
private theorem frame_connectionFormCovDeriv_variable_commutator
    {B : V → V →L[ℝ] W →L[ℝ] W} {s : V → W} {X Y : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    connectionFormCovDeriv B (fun y => connectionFormCovDeriv B s (Y y) y) (X x) x -
      connectionFormCovDeriv B (fun y => connectionFormCovDeriv B s (X y) y) (Y x) x =
        connectionFormCurvature B x (X x) (Y x) (s x) +
          connectionFormCovDeriv B s (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) x := by
  have hc := connectionFormCovDeriv_commutator hB hs (X x) (Y x)
  simp only [connectionFormCovDeriv] at hc ⊢
  rw [show (fun y => fderiv ℝ s y (Y y) + B y (Y y) (s y)) =
    (fun y => connectionFormCovDeriv B s (Y y) y) from rfl,
    show (fun y => fderiv ℝ s y (X y) + B y (X y) (s y)) =
    (fun y => connectionFormCovDeriv B s (X y) y) from rfl,
    frame_fderiv_connectionFormCovDeriv_variable hB hs hY,
    frame_fderiv_connectionFormCovDeriv_variable hB hs hX]
  simp only [connectionFormCovDeriv, map_sub, sub_apply]
  rw [← hc]
  abel

end VariableCommutator

section FrameChartDirections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contDiffAt_frameChartDirection (a : M) (X : ∀ y : M, TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (T% X)) {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    ContDiffAt ℝ ∞ (frameChartDirection a X) z := by
  have hsrc : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hbase : (extChartAt I a).symm z ∈
      (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
  have hcoord := (contMDiffAt_section_iff_chartE I a X hbase).mp
    (hX ((extChartAt I a).symm z))
  have hsymm := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  exact (hcoord.comp z hsymm).contDiffAt

omit [I.Boundaryless] in
theorem frameChartDirection_center (a : M) (X : ∀ y : M, TangentSpace I y) :
    frameChartDirection a X (extChartAt I a a) =
      tangentSpaceModelContinuousLinearEquiv (I := I) a (X a) := by
  rw [frameChartDirection, (extChartAt I a).left_inv (mem_extChartAt_source a)]
  simp only [chartESectionRepr,
    TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H a),
    mfderiv_extChartAt_self,
    tangentSpaceModelContinuousLinearEquiv_apply]
  rfl
end FrameChartDirections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : M → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [∀ x, IsTopologicalAddGroup (B x)]
  [∀ x, ContinuousSMul ℝ (B x)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B I]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [T2Space M]
    [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)] in
private theorem contDiffAt_frameFiberCoordinates
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] {f : V → M} {s : ∀ y, B (f y)} {x : V}
    (hs : ContMDiffAt 𝓘(ℝ, V) (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, s y⟩ : TotalSpace F B)) x)
    (he : f x ∈ e.baseSet) :
    ContDiffAt ℝ ∞ (fun y => e.continuousLinearMapAt ℝ (f y) (s y)) x := by
  have h := (e.contMDiffAt_iff (IB := I) (e.mem_source.mpr he)).mp hs
  apply (h.2.congr_of_eventuallyEq ?_).contDiffAt
  filter_upwards [h.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (s y)

/-- The inverse-chart curvature is the intrinsic Riemann operator of the
actual connection. Smooth section extensions only evaluate intrinsic curvature;
no global frame or normal-frame identity is assumed. -/
theorem chartConnectionCurvature_inverseChart_eq_riemannOp [I.Boundaryless]
    (cov : CovariantDerivative I F B) [hcov : cov.ContMDiffCovariantDerivative ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M))
    [MemTrivializationAtlas e] (a : M) (he : a ∈ e.baseSet) (X Y : E) (u : F) :
    connectionFormCurvature (chartConnectionForm cov e (extChartAt I a).symm)
      (extChartAt I a a) X Y u =
      e.continuousLinearMapAt ℝ a
        (riemannOp cov a ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm X)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm Y) (e.symmL ℝ a u)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨XV, hXV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) a
    ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm X)
  obtain ⟨YV, hYV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) a
    ((tangentSpaceModelContinuousLinearEquiv (I := I) a).symm Y)
  obtain ⟨s, hs⟩ := ContMDiffSection.exists_eq_at (I := I) (F := F)
    (V := B) (n := (⊤ : ℕ∞)) a (e.symmL ℝ a u)
  let z := extChartAt I a a
  let φ : E → M := (extChartAt I a).symm
  let A := chartConnectionForm cov e φ
  let co (t : ∀ y, B y) (w : E) := e.continuousLinearMapAt ℝ (φ w) (t (φ w))
  have hz : z ∈ (extChartAt I a).target := mem_extChartAt_target a
  have hφz : φ z = a := (extChartAt I a).left_inv (mem_extChartAt_source a)
  have hφ {w : E} (hw : w ∈ (extChartAt I a).target) :
      ContMDiffAt 𝓘(ℝ, E) I ∞ φ w :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hw)
  have hez : φ z ∈ e.baseSet := hφz ▸ he
  have htrans (Z : ∀ y, TangentSpace I y) (t : ∀ y, B y)
      (ht : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% t)) :
      co (covApply cov Z t) =ᶠ[𝓝 z]
        fun w => connectionFormCovDeriv A (co t) (frameChartDirection a Z w) w := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz,
      (hφ hz).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hez)] with w hw hew
    have hh := chartConnectionForm_covariantDerivative cov e
      ((hφ hw).mdifferentiableAt (by simp)) ((ht (φ w)).mdifferentiableAt (by simp))
      hew (frameChartDirection a Z w)
    rw [mfderiv_inverseChart_frameChartDirection a Z hw] at hh
    exact hh
  have hcovS (Z : ∀ y, TangentSpace I y)
      (hZ : ContMDiff I I.tangent ∞ (T% Z)) :
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (covApply cov Z s)) := by
    rw [← contMDiffOn_univ]
    exact covApply_contMDiffOn hZ (by simpa using s.contMDiff)
  have hiter (Z W : ∀ y, TangentSpace I y)
      (hW : ContMDiff I I.tangent ∞ (T% W)) :
      connectionFormCovDeriv A
        (fun w => connectionFormCovDeriv A (co s) (frameChartDirection a W w) w)
        (frameChartDirection a Z z) z = co (covApply cov Z (covApply cov W s)) z := by
    have hw := htrans W s s.contMDiff
    have hh := (htrans Z (covApply cov W s) (hcovS W hW)).self_of_nhds
    rw [hh]
    simp only [connectionFormCovDeriv, hw.fderiv_eq, hw.self_of_nhds]
  have hco : ContDiffAt ℝ 2 (co s) z :=
    (contDiffAt_frameFiberCoordinates e ((s.contMDiff (φ z)).comp z (hφ hz)) hez).of_le
      (by norm_num)
  have hA : DifferentiableAt ℝ A z :=
    (contDiffAt_chartConnectionForm cov hcov e (hφ hz) hez).differentiableAt (by simp)
  have hcomm := frame_connectionFormCovDeriv_variable_commutator hA hco
    ((contDiffAt_frameChartDirection a XV XV.contMDiff hz).differentiableAt (by simp))
    ((contDiffAt_frameChartDirection a YV YV.contMDiff hz).differentiableAt (by simp))
  rw [hiter XV YV YV.contMDiff, hiter YV XV XV.contMDiff] at hcomm
  have hX : frameChartDirection a XV z = X := by
    rw [frameChartDirection_center, hXV, ContinuousLinearEquiv.apply_symm_apply]
  have hY : frameChartDirection a YV z = Y := by
    rw [frameChartDirection_center, hYV, ContinuousLinearEquiv.apply_symm_apply]
  have hu : co s z = u := by
    dsimp only [co]
    rw [hφz, hs, e.continuousLinearMapAt_symmL he]
  let Zbr := VectorField.mlieBracket I XV YV
  have hbr : fderiv ℝ (frameChartDirection a YV) z (frameChartDirection a XV z) -
      fderiv ℝ (frameChartDirection a XV) z (frameChartDirection a YV z) =
      frameChartDirection a Zbr z := by
    rw [frameChartDirection_center, frameChartDirection_center,
      frameChartDirection_center]
    exact (mlieBracket_eq_chart_fderiv_diff_at_center a XV YV
      (by simpa only [(isOpen_extChartAt_target a).interior_eq] using hz)).symm
  have hZbr : co (covApply cov Zbr s) z =
      connectionFormCovDeriv A (co s) (frameChartDirection a Zbr z) z :=
    (htrans Zbr s s.contMDiff).self_of_nhds
  rw [hbr, ← hZbr, hX, hY, hu] at hcomm
  have hR := riemannOp_apply_smooth cov XV.contMDiff YV.contMDiff s.contMDiff (x := a)
  rw [hXV, hYV, hs] at hR
  rw [hR, riemannSec, map_sub, map_sub]
  have hh := (eq_sub_iff_add_eq).mpr hcomm.symm
  dsimp only [co, covApply, Zbr] at hh
  rw [hφz] at hh
  exact hh

end
end IndexTheory.Index
