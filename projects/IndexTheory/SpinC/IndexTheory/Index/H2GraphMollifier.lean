import IndexTheory.Index.SecondDifferentiatedWeakEquation
import IndexTheory.Index.H1GraphMollifier

/-! Second jets of the SAME canonical graph mollification. Every coefficient
bound and differentiated right-hand side is derived from the displayed weak
equation and ordered jets. -/
noncomputable section
namespace IndexTheory.Index.H2GraphMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity WeakMollifier
open CompactCoefficientLpLimit FirstOrderSmoothCommutator
open SecondDifferentiatedWeakEquation
open CoefficientExtension SupportedMollification
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

omit [FiniteDimensional ℝ W] in
/-- A first derivative of a smooth coefficient times the canonical
mollification converges to the genuine weak product-rule partial. -/
theorem tendsto_partial_coefficient_mollify_sub
    (j : Fin d) (U Uj : Lp V 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj x)) (fun x => L (U x)) Set.univ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm
      (fun x => fderiv ℝ (fun y => a y (mollify volume ρ ε U y)) x (dirs j) -
        ((fderiv ℝ a x (dirs j)) (U x) + a x (Uj x))) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hmeas (Q : Lp V 2 (volume : Measure E)) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun x => mollify volume ρ ε Q x - Q x) volume := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact (((scalar_kernel_bound volume hρ.continuous hc hn hm hε Q (Lp.memLp Q)).2.1).sub
      (Lp.memLp Q)).aestronglyMeasurable
  have hA := tendsto_eLpNorm_compact_coefficient_apply
    ((ha.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hac.fderiv_apply ℝ (dirs j)) (hmeas U)
    (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm U (Lp.memLp U))
  have hB := tendsto_eLpNorm_compact_coefficient_apply ha.continuous hac (hmeas Uj)
    (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm Uj (Lp.memLp Uj))
  have hlim := hA.add hB
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu := contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have he : (fun x => fderiv ℝ (fun y => a y (mollify volume ρ ε U y)) x (dirs j) -
        ((fderiv ℝ a x (dirs j)) (U x) + a x (Uj x))) =
      (fun x => (fderiv ℝ a x (dirs j)) (mollify volume ρ ε U x) -
        (fderiv ℝ a x (dirs j)) (U x)) +
      (fun x => a x (mollify volume ρ ε Uj x) - a x (Uj x)) := by
    funext x
    rw [fderiv_clm_apply ((ha.differentiable (by simp)).differentiableAt)
      ((hu.differentiable (by simp)).differentiableAt)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Pi.add_apply, fderiv_mollify_eq_mollify_weak_partial j U Uj hU hρ hc hε]
    abel
  rw [he]
  exact eLpNorm_add_le (by norm_num)

/-- Ordered second derivatives commute with the same canonical kernel by
two successive applications of the actual first weak-partial identity. -/
theorem second_partial_mollify_eq
    (i j : Fin d) (U Ui Uij : Lp V 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui x)) (fun x => L (U x)) Set.univ)
    (hUi : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uij x)) (fun x => L (Ui x)) Set.univ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) x (dirs j) =
      mollify volume ρ ε Uij x := by
  have he : (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) =
      mollify volume ρ ε Ui := funext fun y =>
    fderiv_mollify_eq_mollify_weak_partial i U Ui hU hρ hc hε y
  rw [he]
  exact fderiv_mollify_eq_mollify_weak_partial j Ui Uij hUi hρ hc hε x

/-- Every ordered second derivative of the ACTUAL operator image of the
same canonical mollification converges to the given ordered weak RHS jet.
No third weak derivative of the input is assumed. -/
theorem tendsto_second_partial_firstOrder_mollify_sub
    (i j : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E))
    (Urr : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F Fi Fij : Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (Uj r x)) (fun x => L (U x)) Set.univ)
    (hUU : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (Urr r s x)) (fun x => L (Uj r x)) Set.univ)
    (hF : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Fi x)) (fun x => L (F x)) Set.univ)
    (hFi : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fij x)) (fun x => L (Fi x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) x (dirs j)) - ⇑Fij)
      2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G, Gj, hG, hGj, hGweak⟩ := exists_Lp_firstRhs_and_partial
    i j U Uj (fun r => Urr r j) Fi Fij (hU j) (fun r => hUU r j) hFi ha hac hb hbc
  have hwG : WeakEquation volume a b dirs (Uj i) G := by
    intro φ hφ hcφ
    rw [integral_congr_ae (hG.mono (fun x hx => congrArg (fun z => φ x • z) hx))]
    exact DifferentiatedWeakEquation.weakEquation_differentiated
      i U Uj F Fi hU hF ha hac hb hbc hw φ hφ hcφ
  let ai (r : Fin d) (x : E) : V →L[ℝ] W := fderiv ℝ (a r) x (dirs i)
  let bi (x : E) : V →L[ℝ] W := fderiv ℝ b x (dirs i)
  have hai (r : Fin d) : ContDiff ℝ ∞ (ai r) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hbi : ContDiff ℝ ∞ bi := (hb.fderiv_right (by simp)).clm_apply contDiff_const
  let A (ε : ℝ) : E → W :=
    (fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε (Uj i))) x (dirs j)) - ⇑Gj
  let B (ε : ℝ) (r : Fin d) : E → W := fun x =>
    fderiv ℝ (fun y => ai r y (mollify volume ρ ε (Uj r) y)) x (dirs j) -
      ((fderiv ℝ (ai r) x (dirs j)) (Uj r x) + ai r x (Urr r j x))
  let C (ε : ℝ) : E → W := fun x =>
    fderiv ℝ (fun y => bi y (mollify volume ρ ε U y)) x (dirs j) -
      ((fderiv ℝ bi x (dirs j)) (U x) + bi x (Uj j x))
  have hA : Tendsto (fun ε => eLpNorm (A ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    H1GraphMollifier.tendsto_partial_firstOrder_mollify_sub j (Uj i) (Urr i) G Gj
      (hUU i) hGweak ha hac hb hbc hwG hρ hc hn hm
  have hB (r : Fin d) : Tendsto (fun ε => eLpNorm (B ε r) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_partial_coefficient_mollify_sub j (Uj r) (Urr r j) (hUU r j)
      (hai r) ((hac r).fderiv_apply ℝ (dirs i)) hρ hc hn hm
  have hC : Tendsto (fun ε => eLpNorm (C ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_partial_coefficient_mollify_sub j U (Uj j) (hU j)
      hbi (hbc.fderiv_apply ℝ (dirs i)) hρ hc hn hm
  have hsum : Tendsto (fun ε => ∑ r, eLpNorm (B ε r) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun r _ => hB r)
  have hlim := (hA.add hsum).add hC
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu := contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have hur (r : Fin d) := contDiff_mollify volume hρ hc hε (Lp.memLp (Uj r))
  have hjet (r : Fin d) : (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs r)) =
      mollify volume ρ ε (Uj r) := funext fun y =>
    fderiv_mollify_eq_mollify_weak_partial r U (Uj r) (hU r) hρ hc hε y
  have hPi : ContDiff ℝ ∞ (firstOrder a b dirs (mollify volume ρ ε (Uj i))) := by
    apply ContDiff.add
    · apply ContDiff.sum
      intro r _
      exact (ha r).clm_apply (((hur i).fderiv_right (by simp)).clm_apply contDiff_const)
    · exact hb.clm_apply (hur i)
  have hprod (r : Fin d) : ContDiff ℝ ∞
      (fun y => ai r y (mollify volume ρ ε (Uj r) y)) := (hai r).clm_apply (hur r)
  have hprodB : ContDiff ℝ ∞ (fun y => bi y (mollify volume ρ ε U y)) := hbi.clm_apply hu
  have hsumP : ContDiff ℝ ∞ (fun y => ∑ r, ai r y (mollify volume ρ ε (Uj r) y)) :=
    ContDiff.sum (fun r _ => hprod r)
  have he : (fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs i)) =
      (fun x => firstOrder a b dirs (mollify volume ρ ε (Uj i)) x +
        (∑ r, ai r x (mollify volume ρ ε (Uj r) x)) + bi x (mollify volume ρ ε U x)) := by
    funext x
    rw [derivative_firstOrder a b dirs
      (fun r => (ha r).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs i), hjet i]
    simp_rw [fderiv_mollify_eq_mollify_weak_partial _ U _ (hU _) hρ hc hε]
    rfl
  have hclass (x : E) :
      fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))
        x (dirs j) =
      fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε (Uj i))) x (dirs j) +
        (∑ r, fderiv ℝ (fun y => ai r y (mollify volume ρ ε (Uj r) y)) x (dirs j)) +
        fderiv ℝ (fun y => bi y (mollify volume ρ ε U y)) x (dirs j) := by
    rw [he, fderiv_fun_add (((hPi.add hsumP).differentiable (by simp)) x)
      ((hprodB.differentiable (by simp)) x),
      fderiv_fun_add ((hPi.differentiable (by simp)) x) ((hsumP.differentiable (by simp)) x),
      fderiv_fun_sum (u := Finset.univ) (fun r _ => (hprod r).differentiable (by simp) x)]
    simp only [add_apply, sum_apply]
  have heq : ((fun x => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) x (dirs j)) - ⇑Fij)
      =ᵐ[volume] A ε + (∑ r, B ε r) + C ε := by
    filter_upwards [hGj] with x hx
    simp only [A, B, C, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rw [hclass, hx]
    simp only [firstRhsPartial, ai, bi, Finset.sum_sub_distrib]
    abel
  rw [eLpNorm_congr_ae heq]
  exact (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans
      (add_le_add (add_le_add le_rfl (eLpNorm_sum_le (by norm_num))) le_rfl))

/-- All six families converge together: value, first jets and ordered second
jets of the SAME mollified input and its actual first-order image. -/
theorem tendsto_h2_graph_mollify
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (Urr : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E)) (Fj : Fin d → Lp W 2 (volume : Measure E))
    (Frr : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (Uj r x)) (fun x => L (U x)) Set.univ)
    (hUU : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (Urr r s x)) (fun x => L (Uj r x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (Fj r x)) (fun x => L (F x)) Set.univ)
    (hFF : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (Frr r s x)) (fun x => L (Fj r x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x (dirs i)) - ⇑(Uj i)) 2 volume)
      (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))
        x (dirs j)) - ⇑(Urr i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs i)) - ⇑(Fj i))
        2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) x (dirs j)) - ⇑(Frr i j))
      2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hbase := H1GraphMollifier.tendsto_h1_graph_mollify U Uj F Fj hU hF ha hac hb hbc hw hρ hc hn hm
  refine ⟨hbase.1, hbase.2.1, ?_, hbase.2.2.1, hbase.2.2.2, ?_⟩
  · intro i j
    apply (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm (Urr i j) (Lp.memLp (Urr i j))).congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simp_rw [second_partial_mollify_eq i j U (Uj i) (Urr i j) (hU i) (hUU i j) hρ hc hε]
  · intro i j
    exact tendsto_second_partial_firstOrder_mollify_sub i j U Uj Urr F (Fj i) (Frr i j)
      hU hUU (hF i) (hFF i j) ha hac hb hbc hw hρ hc hn hm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A single derived compact buffer contains the smooth mollified value,
its actual operator image and all first and ordered second classical jets.
All six families have actual L2 membership. -/
theorem exists_mollified_graph_second_jet_support_buffer
    (U : Lp V 2 (volume : Measure E))
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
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
        (∀ i,
          (MemLp (fun x => fderiv ℝ s x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ s x (dirs i)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ f x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ f x (dirs i)) ⊆ L)) ∧
        ∀ i j,
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) ⊆ L) := by
  obtain ⟨ε₀, hε₀, L, hL, hLΩ, hbuf⟩ :=
    H1GraphSupport.exists_mollified_graph_first_jet_support_buffer U ha hb hK hΩ hKΩ hUs hρ hc
  refine ⟨ε₀, hε₀, L, hL, hLΩ, ?_⟩
  intro ε hε hεlt
  have h := hbuf ε hε hεlt
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_⟩
  intro i j
  have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) :=
    (h.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hf : ContDiff ℝ ∞ (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) :=
    (h.2.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hsc : HasCompactSupport (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (h.2.2.2.2 i).1.2
  have hfc : HasCompactSupport
      (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (h.2.2.2.2 i).2.2
  exact ⟨⟨((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hsc.fderiv_apply ℝ (dirs j)),
      (tsupport_fderiv_apply_subset ℝ (dirs j)).trans (h.2.2.2.2 i).1.2⟩,
    ⟨((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hfc.fderiv_apply ℝ (dirs j)),
      (tsupport_fderiv_apply_subset ℝ (dirs j)).trans (h.2.2.2.2 i).2.2⟩⟩

/-- Local coefficients and one common compact support produce the SAME
canonical smooth graph approximants, with all six second-jet families.
The compact extension and buffer are constructed internally. -/
theorem exists_supported_local_h2_graph_mollification
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (Urr : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E)) (Fj : Fin d → Lp W 2 (volume : Measure E))
    (Frr : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (Uj r x)) (fun x => L (U x)) Set.univ)
    (hUU : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (Urr r s x)) (fun x => L (Uj r x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (Fj r x)) (fun x => L (F x)) Set.univ)
    (hFF : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (Frr r s x)) (fun x => L (Fj r x)) Set.univ)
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
        (∀ i,
          (MemLp (fun x => fderiv ℝ s x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ s x (dirs i)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ f x (dirs i)) 2 volume ∧
            tsupport (fun x => fderiv ℝ f x (dirs i)) ⊆ L)) ∧
        ∀ i j,
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ s y (dirs i)) x (dirs j)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y (dirs i)) x (dirs j)) ⊆ L)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x (dirs i)) - ⇑(Uj i)) 2 volume)
      (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))
        x (dirs j)) - ⇑(Urr i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs i)) - ⇑(Fj i))
        2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) x (dirs j)) - ⇑(Frr i j))
      2 volume) (𝓝[>] 0) (𝓝 0)) := by
  let ae : Fin d → E → V →L[ℝ] W := fun r => compactExtension hK hΩ hKΩ (a r)
  let be : E → V →L[ℝ] W := compactExtension hK hΩ hKΩ b
  have hae : ∀ r, ContDiff ℝ ∞ (ae r) := fun r => contDiff_compactExtension hK hΩ hKΩ (ha r)
  have haec : ∀ r, HasCompactSupport (ae r) := fun r => hasCompactSupport_compactExtension hK hΩ hKΩ (a r)
  have hbe : ContDiff ℝ ∞ be := contDiff_compactExtension hK hΩ hKΩ hb
  have hbec : HasCompactSupport be := hasCompactSupport_compactExtension hK hΩ hKΩ b
  have hwe : WeakEquation volume ae be dirs U F :=
    LocalGlobalWeakEquation.weakEquation_compactExtension_of_local_tests volume a b dirs U F
      hK hΩ hKΩ hUs hFs hw
  obtain ⟨O,hO,hKO,hηO⟩ := eventually_nhdsSet_iff_exists.mp
    (compactCutoff_spec hK hΩ hKΩ).2.2.2.1
  obtain ⟨ε₀,hε₀,L,hL,hLO,hbuf⟩ := exists_mollified_graph_second_jet_support_buffer
    U hae hbe hK (hO.inter hΩ) (fun x hx => ⟨hKO hx,hKΩ hx⟩) hUs hρ hc
  have he (ε : ℝ) (hε : 0 < ε) (hεlt : ε < ε₀) :
      firstOrder ae be dirs (mollify volume ρ ε U) = firstOrder a b dirs (mollify volume ρ ε U) := by
    have hs := (hbuf ε hε hεlt).2.2.1.2
    apply firstOrder_eq_of_coefficients_eq_on_tsupport
    · intro x hx r
      have hxO := (hLO (hs hx)).1
      simp only [ae, compactExtension, hηO x hxO, one_smul]
    · intro x hx
      have hxO := (hLO (hs hx)).1
      simp only [be, compactExtension, hηO x hxO, one_smul]
  have hg := tendsto_h2_graph_mollify U Uj Urr F Fj Frr hU hUU hF hFF
    hae haec hbe hbec hwe hρ hc hn hm
  refine ⟨⟨ε₀,hε₀,L,hL,fun x hx => (hLO hx).2,?_⟩,
    hg.1,hg.2.1,hg.2.2.1,?_,?_,?_⟩
  · intro ε hε hεlt
    simpa only [he ε hε hεlt] using hbuf ε hε hεlt
  · apply hg.2.2.2.1.congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i
    apply (hg.2.2.2.2.1 i).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]
  · intro i j
    apply (hg.2.2.2.2.2 i j).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεlt
    rw [he ε hε hεlt]

end IndexTheory.Index.H2GraphMollifier
