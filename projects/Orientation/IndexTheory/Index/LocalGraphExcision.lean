import IndexTheory.Index.EquivariantRadialLink
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.LocalGraphExcision
open Set Metric Topology
variable {E F K : Type*} [NormedAddCommGroup E]
  [Zero F] [NormedAddCommGroup K]

/-- The actual open graph ball inside the literal full zero set. -/
def zeroBall (f : E → F) (P : E → K) (δ r : ℝ) : Set {x : E // f x=0} :=
  {x | x.val ∈ ball 0 δ ∧ ‖P x.val‖ < r}

/-- The retained complement is defined in the full genuine zero set. -/
def exterior (f : E → F) (P : E → K) (δ r : ℝ) : Set {x : E // f x=0} :=
  (zeroBall f P δ r)ᶜ

/-- The actual open graph ball is open in the full zero-set topology. -/
theorem isOpen_zeroBall (f : E → F) (P : E → K) (hP : Continuous P) (δ r : ℝ) :
    IsOpen (zeroBall f P δ r) :=
  (isOpen_ball.preimage continuous_subtype_val).inter
    (isOpen_lt (hP.comp continuous_subtype_val).norm continuous_const)

/-- The actual recovery identity identifies the ENTIRE small zero-set ball,
not just the image of some chosen local points. -/
theorem image_zeroBall
    (f : E → F) (P : E → K) {ε δ r : ℝ} (hrε : r < ε) (φ : K → E)
    (hval : ∀ v ∈ ball 0 ε, φ v ∈ ball 0 δ ∧ f (φ v)=0 ∧ P (φ v)=v)
    (hrec : ∀ x ∈ ball 0 δ, f x=0 → φ (P x)=x) :
    Subtype.val '' zeroBall f P δ r=φ '' ball 0 r := by
  ext x
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨P x.val,mem_ball_zero_iff.mpr hx.2,?_⟩
    exact hrec x.val hx.1 x.property
  · rintro ⟨v,hv,rfl⟩
    have hvε : v ∈ ball 0 ε := mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hv).trans hrε)
    obtain ⟨hδ,hf,hp⟩ := hval v hvε
    exact ⟨⟨φ v,hf⟩,⟨hδ,by rw [hp];exact mem_ball_zero_iff.mp hv⟩,rfl⟩

variable [NormedSpace ℝ K]

/-- A compact closed kernel ball remains wholly inside the IFT recovery region.
Its image is precisely the closure of the open graph ball. -/
theorem closure_image_ball [ProperSpace K]
    {ε r : ℝ} (hr : 0 < r) (hrε : r < ε) (φ : K → E)
    (hφ : ContinuousOn φ (ball 0 ε)) :
    closure (φ '' ball 0 r)=φ '' closedBall 0 r := by
  have hs : closedBall (0 : K) r ⊆ ball 0 ε := by
    intro v hv
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans_lt hrε)
  have hclosed : IsClosed (φ '' closedBall 0 r) :=
    (isCompact_closedBall (0 : K) r |>.image_of_continuousOn (hφ.mono hs)).isClosed
  apply Subset.antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall) hclosed
  · have hc : ContinuousOn φ (closure (ball (0 : K) r)) := by
      rw [closure_ball _ hr.ne']; exact hφ.mono hs
    simpa only [closure_ball _ hr.ne'] using hc.image_closure

/-- The full topological frontier of the retained complement equals exactly
the genuine local nonlinear kernel-radius link. No additional frontier component
can occur at the outer recovery radius. This is a frontier theorem, not yet a
smooth oriented-manifold boundary theorem. -/
theorem frontier_exterior [ProperSpace K]
    (f : E → F) (P : E → K) (hP : Continuous P)
    {ε δ r : ℝ} (hr : 0 < r) (hrε : r < ε) (φ : K → E)
    (hφ : ContinuousOn φ (ball 0 ε))
    (hval : ∀ v ∈ ball 0 ε, φ v ∈ ball 0 δ ∧ f (φ v)=0 ∧ P (φ v)=v)
    (hrec : ∀ x ∈ ball 0 δ, f x=0 → φ (P x)=x) :
    frontier (exterior f P δ r)=
      {x : {x : E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r} := by
  have hcl : closure (zeroBall f P δ r)=
      {x : {x : E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖ ≤ r} := by
    have hi : IsInducing (Subtype.val : {x : E // f x=0} → E) := ⟨rfl⟩
    rw [hi.closure_eq_preimage_closure_image (zeroBall f P δ r),
      image_zeroBall f P hrε φ hval hrec,closure_image_ball hr hrε φ hφ]
    ext x
    constructor
    · rintro ⟨v,hv,hvx⟩
      have hvε : v ∈ ball 0 ε := mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hv).trans_lt hrε)
      obtain ⟨hδ,_,hp⟩ := hval v hvε
      change x.val ∈ ball 0 δ ∧ ‖P x.val‖ ≤ r
      rw [← hvx]
      exact ⟨hδ,by rw [hp];exact mem_closedBall_zero_iff.mp hv⟩
    · rintro ⟨hx,hp⟩
      exact ⟨P x.val,mem_closedBall_zero_iff.mpr hp,hrec x.val hx x.property⟩
  rw [exterior,frontier_compl,frontier,(isOpen_zeroBall f P hP δ r).interior_eq,hcl]
  ext x
  change (x.val ∈ ball 0 δ ∧ ‖P x.val‖ ≤ r) ∧
      ¬(x.val ∈ ball 0 δ ∧ ‖P x.val‖ < r) ↔
        x.val ∈ ball 0 δ ∧ ‖P x.val‖=r
  constructor
  · rintro ⟨⟨hx,hle⟩,hn⟩
    exact ⟨hx,le_antisymm hle (not_lt.mp (fun hlt => hn ⟨hx,hlt⟩))⟩
  · rintro ⟨hx,heq⟩
    exact ⟨⟨hx,heq.le⟩,fun h => (lt_irrefl r) (heq ▸ h.2)⟩

omit [NormedSpace ℝ K] in
/-- Compactness of the actual full zero set gives compactness of the retained
complement in its original subtype topology. -/
theorem isCompact_exterior
    (f : E → F) (P : E → K) (hP : Continuous P) (δ r : ℝ)
    (hc : IsCompact {x : E | f x=0}) : IsCompact (exterior f P δ r) := by
  let : CompactSpace {x : E // f x=0} := isCompact_iff_compactSpace.mp hc
  exact (isOpen_zeroBall f P hP δ r).isClosed_compl.isCompact
end IndexTheory.Index.LocalGraphExcision
#lint- only unusedArguments simpNF synTaut
