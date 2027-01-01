import IndexTheory.Index.DifferentiatedWeakEquation
import IndexTheory.Index.WeakMollifier
import IndexTheory.Index.FirstOrderSmoothCommutator
import IndexTheory.Index.FirstOrderWeakPartials
import IndexTheory.Index.WeakPartialSupport
import IndexTheory.Index.SupportedMollification

/-! Fixed continuous compact operator coefficients preserve actual L2
convergence. The uniform coefficient bound is derived from compact support,
and the raw-family theorem needs measurability only eventually. -/

noncomputable section
namespace IndexTheory.Index.CompactCoefficientLpLimit
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {d : ℕ} {V W T : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Multiplication by a fixed continuous compact matrix coefficient preserves
L2 convergence along any filter. No uniform bound is supplied as input. -/
theorem tendsto_eLpNorm_compact_coefficient_apply
    {a : E → V →L[ℝ] W} (ha : Continuous a) (hc : HasCompactSupport a)
    {l : Filter T} {u : T → E → V} {u₀ : E → V}
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (fun x => u t x - u₀ x) volume)
    (hlim : Tendsto (fun t => eLpNorm (fun x => u t x - u₀ x) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a x (u t x) - a x (u₀ x)) 2 volume)
      l (𝓝 0) := by
  obtain ⟨C, hC⟩ := ha.bounded_above_of_compact_support hc
  have hbound : ∀ᶠ t in l,
      eLpNorm (fun x => a x (u t x - u₀ x)) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (fun x => u t x - u₀ x) 2 volume := by
    filter_upwards [hmeas] with t ht
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂
        ht ha.aestronglyMeasurable)
    exact Eventually.of_forall fun x => ((a x).le_opNorm (u t x - u₀ x)).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hscaled := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
    (Or.inr (by simp))
  have hweighted : Tendsto (fun t => eLpNorm (fun x => a x (u t x - u₀ x)) 2 volume)
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hscaled) (Eventually.of_forall fun _ => bot_le) hbound
  simpa only [map_sub] using hweighted

/-- Actual ordinary L2 families need no extra measurability premise. -/
theorem tendsto_eLpNorm_compact_coefficient_apply_Lp
    {a : E → V →L[ℝ] W} (ha : Continuous a) (hc : HasCompactSupport a)
    {l : Filter T} {u : T → Lp V 2 (volume : Measure E)} {u₀ : Lp V 2 (volume : Measure E)}
    (hlim : Tendsto (fun t => eLpNorm (fun x => u t x - u₀ x) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a x (u t x) - a x (u₀ x)) 2 volume)
      l (𝓝 0) := by
  exact tendsto_eLpNorm_compact_coefficient_apply ha hc
    (Eventually.of_forall fun t => ((Lp.memLp (u t)).sub (Lp.memLp u₀)).aestronglyMeasurable)
    hlim

end IndexTheory.Index.CompactCoefficientLpLimit

namespace IndexTheory.Index.H1GraphMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity WeakMollifier
open DifferentiatedWeakEquation FirstOrderSmoothCommutator CompactCoefficientLpLimit
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- A first partial of the ACTUAL classical operator image converges to the
supplied first weak partial of its original RHS, using the same kernel. -/
theorem tendsto_partial_firstOrder_mollify_sub
    (l : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F Fl : Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Fl x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs l)) - ⇑Fl)
      2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G,hG,hwG⟩ := exists_Lp_differentiated_rhs l U Uj F Fl hU hF ha hac hb hbc hw
  let A (ε : ℝ) : E → W := firstOrder a b dirs (mollify volume ρ ε (Uj l)) - ⇑G
  let B (ε : ℝ) (j : Fin d) : E → W := fun x =>
    (fderiv ℝ (a j) x (dirs l)) (mollify volume ρ ε (Uj j) x) -
      (fderiv ℝ (a j) x (dirs l)) (Uj j x)
  let C (ε : ℝ) : E → W := fun x =>
    (fderiv ℝ b x (dirs l)) (mollify volume ρ ε U x) - (fderiv ℝ b x (dirs l)) (U x)
  have hA : Tendsto (fun ε => eLpNorm (A ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_graph_mollify_of_compact_coefficients volume ha hac hb hbc dirs
      (Lp.memLp (Uj l)) (Lp.memLp G) hwG hρ hc hn hm).2
  have hmeas (Q : Lp V 2 (volume : Measure E)) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun x => mollify volume ρ ε Q x - Q x) volume := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact (((scalar_kernel_bound volume hρ.continuous hc hn hm hε Q (Lp.memLp Q)).2.1).sub
      (Lp.memLp Q)).aestronglyMeasurable
  have hB (j : Fin d) : Tendsto (fun ε => eLpNorm (B ε j) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_eLpNorm_compact_coefficient_apply
      (((ha j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hac j).fderiv_apply ℝ (dirs l)) (hmeas (Uj j))
      (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm (Uj j) (Lp.memLp (Uj j)))
  have hC : Tendsto (fun ε => eLpNorm (C ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_eLpNorm_compact_coefficient_apply
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hbc.fderiv_apply ℝ (dirs l)) (hmeas U)
      (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm U (Lp.memLp U))
  have hsum : Tendsto (fun ε => ∑ j, eLpNorm (B ε j) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hB j)
  have hlim := (hA.add hsum).add hC
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu : ContDiff ℝ ∞ (mollify volume ρ ε U) :=
    contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have hjet (j : Fin d) : (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs j)) =
      mollify volume ρ ε (Uj j) :=
    funext fun y => fderiv_mollify_eq_mollify_weak_partial j U (Uj j) (hU j) hρ hc hε y
  have hclass (x : E) :
      fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs l) =
        firstOrder a b dirs (mollify volume ρ ε (Uj l)) x +
          (∑ j, (fderiv ℝ (a j) x (dirs l)) (mollify volume ρ ε (Uj j) x)) +
            (fderiv ℝ b x (dirs l)) (mollify volume ρ ε U x) := by
    rw [derivative_firstOrder a b dirs
      (fun j => (ha j).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs l), hjet l]
    simp_rw [fderiv_mollify_eq_mollify_weak_partial _ U _ (hU _) hρ hc hε]
  have he : ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs l)) - ⇑Fl)
      =ᵐ[volume] A ε + (∑ j, B ε j) + C ε := by
    filter_upwards [hG] with x hx
    simp only [A, B, C, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rw [hclass, hx, Finset.sum_sub_distrib]
    abel
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans
      (add_le_add (add_le_add le_rfl (eLpNorm_sum_le (by norm_num))) le_rfl))

/-- Value and ALL first jets of both the same canonical mollification and
its actual first-order image converge in the original ordinary L2 norms. -/
theorem tendsto_h1_graph_mollify
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E)) (Fj : Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x (dirs j)) - ⇑(Uj j)) 2 volume)
      (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs j)) - ⇑(Fj j))
        2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hg := tendsto_graph_mollify_of_compact_coefficients volume ha hac hb hbc dirs
    (Lp.memLp U) (Lp.memLp F) hw hρ hc hn hm
  exact ⟨hg.1, fun j => (tendsto_mollify_and_partial_sub_eLpNorm j U (Uj j)
    (hU j) hρ hc hn hm).2, hg.2, fun j =>
      tendsto_partial_firstOrder_mollify_sub j U Uj F (Fj j) hU (hF j) ha hac hb hbc hw hρ hc hn hm⟩

end IndexTheory.Index.H1GraphMollifier

/-! Actual AE support of first weak partials and differentiated sources,
and common compact support for the classical mollified graph and its jets. -/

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

/-- First weak partials and the actual differentiated source family inherit
the same closed AE support from U and F, without derivative-support inputs. -/
theorem exists_supported_differentiated_rhs_family
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E))
    (Fj : Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hac : ∀ j, HasCompactSupport (a j))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {K : Set E} (hK : IsClosed K)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    (hFs : ∀ᵐ x ∂volume, x ∉ K → F x = 0) :
    ∃ G : Fin d → Lp W 2 (volume : Measure E),
      (∀ j, ∀ᵐ x ∂volume, x ∉ K → Uj j x = 0) ∧
      (∀ j, ∀ᵐ x ∂volume, x ∉ K → Fj j x = 0) ∧
      ∀ l,
        (⇑(G l) =ᵐ[volume] fun x => Fj l x -
          (∑ j, (fderiv ℝ (a j) x (dirs l)) (Uj j x)) -
          (fderiv ℝ b x (dirs l)) (U x)) ∧
        WeakEquation volume a b dirs (Uj l) (G l) ∧
        (∀ᵐ x ∂volume, x ∉ K → G l x = 0) := by
  have hUjs (j : Fin d) : ∀ᵐ x ∂volume, x ∉ K → Uj j x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial j U (Uj j) (hU j) hK hUs
  have hFjs (j : Fin d) : ∀ᵐ x ∂volume, x ∉ K → Fj j x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial j F (Fj j) (hF j) hK hFs
  choose G hGe hGw using fun l => DifferentiatedWeakEquation.exists_Lp_differentiated_rhs
    l U Uj F (Fj l) hU (hF l) ha hac hb hbc hw
  refine ⟨G, hUjs, hFjs, fun l => ⟨hGe l, hGw l, ?_⟩⟩
  have hall : ∀ᵐ x ∂volume, ∀ j, x ∉ K → Uj j x = 0 := ae_all_iff.mpr hUjs
  filter_upwards [hGe l, hUs, hFjs l, hall] with x hGx hUx hFx hUjx
  intro hx
  have hz (j : Fin d) : Uj j x = 0 := hUjx j hx
  rw [hGx]
  simp only [hFx hx, hUx hx, hz, map_zero, Finset.sum_const_zero, sub_zero]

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

namespace IndexTheory.Index.H1GraphMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity CoefficientExtension SupportedMollification
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- A local weak equation on the original coefficients has actual supported
smooth graph approximants with all first jets converging. Compact coefficient
extensions and one common support buffer are constructed internally. -/
theorem exists_supported_local_h1_graph_mollification
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E)) (Fj : Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hF : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fj j x)) (fun x => L (F x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} {b : E → V →L[ℝ] W}
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    (hFs : ∀ᵐ x ∂volume, x ∉ K → F x = 0)
    (hw : WeightedFirstOrderDistribution.WeakEquationOn volume Ω a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧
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
            tsupport (fun x => fderiv ℝ f x (dirs j)) ⊆ L)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x (dirs j)) - ⇑(Uj j)) 2 volume)
      (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs j)) - ⇑(Fj j))
        2 volume) (𝓝[>] 0) (𝓝 0)) := by
  let ae : Fin d → E → V →L[ℝ] W := fun j => compactExtension hK hΩ hKΩ (a j)
  let be : E → V →L[ℝ] W := compactExtension hK hΩ hKΩ b
  have hae : ∀ j, ContDiff ℝ ∞ (ae j) := fun j => contDiff_compactExtension hK hΩ hKΩ (ha j)
  have haec : ∀ j, HasCompactSupport (ae j) := fun j => hasCompactSupport_compactExtension hK hΩ hKΩ (a j)
  have hbe : ContDiff ℝ ∞ be := contDiff_compactExtension hK hΩ hKΩ hb
  have hbec : HasCompactSupport be := hasCompactSupport_compactExtension hK hΩ hKΩ b
  have hwe : WeakEquation volume ae be dirs U F :=
    LocalGlobalWeakEquation.weakEquation_compactExtension_of_local_tests volume a b dirs U F
      hK hΩ hKΩ hUs hFs hw
  obtain ⟨O,hO,hKO,hηO⟩ := eventually_nhdsSet_iff_exists.mp
    (compactCutoff_spec hK hΩ hKΩ).2.2.2.1
  obtain ⟨ε₀,hε₀,L,hL,hLO,hbuf⟩ := H1GraphSupport.exists_mollified_graph_first_jet_support_buffer
    U hae hbe hK (hO.inter hΩ) (fun x hx => ⟨hKO hx,hKΩ hx⟩) hUs hρ hc
  have he (ε : ℝ) (hε : 0 < ε) (hεlt : ε < ε₀) :
      firstOrder ae be dirs (mollify volume ρ ε U) = firstOrder a b dirs (mollify volume ρ ε U) := by
    have hs := (hbuf ε hε hεlt).2.2.1.2
    apply firstOrder_eq_of_coefficients_eq_on_tsupport
    · intro x hx j
      have hxO := (hLO (hs hx)).1
      simp only [ae, compactExtension, hηO x hxO, one_smul]
    · intro x hx
      have hxO := (hLO (hs hx)).1
      simp only [be, compactExtension, hηO x hxO, one_smul]
  have hg := tendsto_h1_graph_mollify U Uj F Fj hU hF hae haec hbe hbec hwe hρ hc hn hm
  refine ⟨⟨ε₀,hε₀,L,hL,fun x hx => (hLO hx).2,?_⟩,hg.1,hg.2.1,?_,?_⟩
  · intro ε hε hεlt
    simpa only [he ε hε hεlt] using hbuf ε hε hεlt
  · apply hg.2.2.1.congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro j
    apply (hg.2.2.2 j).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]

end IndexTheory.Index.H1GraphMollifier
