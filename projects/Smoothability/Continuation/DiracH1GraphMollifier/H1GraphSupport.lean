import Continuation.DiracH1GraphMollifier.OriginalModel

/-! Selected literal donor declarations. Exact fixed Git ranges, hashes,
accepted API reuse and source-only status are recorded in source-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.H1GraphSupport
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal Pointwise
open FirstOrderGraphMollification L2ApproximateIdentity

variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))
/-- A derived common compact buffer contains the actual mollified value,
its actual first-order image, and every classical first partial of both.
All these functions belong to L2 and both values are smooth. No weak equation
or kernel normalization is needed for this regularity/support statement. -/
theorem exists_mollified_graph_first_jet_support_buffer
    (U : Lp V 2 (volume : Measure E))
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        let s := mollify volume ρ ε U
        let f := firstOrder a b dirs s
        ContDiff ℝ ∞ s ∧ ContDiff ℝ ∞ f ∧
        (MemLp s 2 volume ∧ tsupport s ⊆ L) ∧
        (MemLp f 2 volume ∧ tsupport f ⊆ L) ∧
        ∀ j,
          (MemLp (fun x => fderiv ℝ s x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ s x (dirs j)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ f x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ f x (dirs j)) ⊆ L) := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : E)
  have hρR : Function.support ρ ⊆ Metric.ball 0 R := (subset_tsupport ρ).trans hR
  obtain ⟨ε₀, hε₀, L, hL, hLΩ, hbuf⟩ :=
    SupportedMollification.exists_uniform_mollify_support_buffer
      (F := V) (volume : Measure E) hK hΩ hKΩ R
  refine ⟨ε₀, hε₀, L, hL, hLΩ, ?_⟩
  intro ε hε hεlt
  let s := mollify volume ρ ε U
  let f := firstOrder a b dirs s
  have hs : ContDiff ℝ ∞ s := contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have hsL : tsupport s ⊆ L := hbuf ρ hρR U hUs ε hε hεlt
  have hsc : HasCompactSupport s := hL.of_isClosed_subset (isClosed_tsupport s) hsL
  have hf : ContDiff ℝ ∞ f := by
    apply ContDiff.add
    · apply ContDiff.sum
      intro j _
      exact (ha j).clm_apply ((hs.fderiv_right (by simp)).clm_apply contDiff_const)
    · exact hb.clm_apply hs
  have hfL : tsupport f ⊆ L :=
    (SupportedMollification.tsupport_firstOrder_subset a b dirs s).trans hsL
  have hfc : HasCompactSupport f := hL.of_isClosed_subset (isClosed_tsupport f) hfL
  refine ⟨hs, hf, ⟨hs.continuous.memLp_of_hasCompactSupport hsc, hsL⟩,
    ⟨hf.continuous.memLp_of_hasCompactSupport hfc, hfL⟩, ?_⟩
  intro j
  exact ⟨⟨((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hsc.fderiv_apply ℝ (dirs j)),
      (tsupport_fderiv_apply_subset ℝ (dirs j)).trans hsL⟩,
    ⟨((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hfc.fderiv_apply ℝ (dirs j)),
      (tsupport_fderiv_apply_subset ℝ (dirs j)).trans hfL⟩⟩

end IndexTheory.Index.H1GraphSupport
