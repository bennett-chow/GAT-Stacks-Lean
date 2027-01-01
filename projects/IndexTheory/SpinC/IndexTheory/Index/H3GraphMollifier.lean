import IndexTheory.Index.H2GraphMollifier
import IndexTheory.Index.FirstDifferentiatedRhsSecondJets

/-! Ordered third jets of the same canonical graph mollification. No fourth
weak input jet, mixed-order rough symmetry or graph-convergence premise. -/
noncomputable section
namespace IndexTheory.Index.H3GraphMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity WeakMollifier
open FirstOrderSmoothCommutator H2GraphMollifier FirstDifferentiatedRhsSecondJets
open SecondDifferentiatedWeakEquation
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem second_partial_add_sum {ι : Type*} [Fintype ι]
    {f h : E → W} {g : ι → E → W}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ r, ContDiff ℝ ∞ (g r)) (hh : ContDiff ℝ ∞ h)
    (v w x : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => f z + (∑ r, g r z) + h z) y v) x w =
      fderiv ℝ (fun y => fderiv ℝ f y v) x w +
      (∑ r, fderiv ℝ (fun y => fderiv ℝ (g r) y v) x w) +
      fderiv ℝ (fun y => fderiv ℝ h y v) x w := by
  have hgs : ContDiff ℝ ∞ (fun z => ∑ r, g r z) := ContDiff.sum (fun r _ => hg r)
  have he : (fun y => fderiv ℝ (fun z => f z + (∑ r, g r z) + h z) y v) =
      (fun y => fderiv ℝ f y v + (∑ r, fderiv ℝ (g r) y v) + fderiv ℝ h y v) := by
    funext y
    rw [fderiv_fun_add (((hf.add hgs).differentiable (by simp)) y)
      ((hh.differentiable (by simp)) y),
      fderiv_fun_add ((hf.differentiable (by simp)) y) ((hgs.differentiable (by simp)) y),
      fderiv_fun_sum (u := Finset.univ) (fun r _ => (hg r).differentiable (by simp) y)]
    simp only [add_apply, sum_apply]
  have hdf : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hdg (r : ι) : ContDiff ℝ ∞ (fun y => fderiv ℝ (g r) y v) :=
    ((hg r).fderiv_right (by simp)).clm_apply contDiff_const
  have hdh : ContDiff ℝ ∞ (fun y => fderiv ℝ h y v) :=
    (hh.fderiv_right (by simp)).clm_apply contDiff_const
  have hdgs : ContDiff ℝ ∞ (fun y => ∑ r, fderiv ℝ (g r) y v) :=
    ContDiff.sum (fun r _ => hdg r)
  rw [he, fderiv_fun_add (((hdf.add hdgs).differentiable (by simp)) x)
    ((hdh.differentiable (by simp)) x),
    fderiv_fun_add ((hdf.differentiable (by simp)) x) ((hdgs.differentiable (by simp)) x),
    fderiv_fun_sum (u := Finset.univ) (fun r _ => (hdg r).differentiable (by simp) x)]
  simp only [add_apply, sum_apply]

omit [FiniteDimensional ℝ W] in
/-- Second derivatives of a fixed smooth compact coefficient times the same
mollified input converge to the actual ordered four-term weak product jet. -/
theorem tendsto_second_partial_coefficient_mollify_sub
    (j k : Fin d) (U Uj Uk Ujk : Lp V 2 (volume : Measure E))
    (hUj : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj x)) (fun x => L (U x)) Set.univ)
    (hUk : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Uk x)) (fun x => L (U x)) Set.univ)
    (hUjk : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Ujk x)) (fun x => L (Uj x)) Set.univ)
    {B : E → V →L[ℝ] W} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (fun z => B z (mollify volume ρ ε U z)) y (dirs j))
        x (dirs k) - secondProduct j k B U Uj Uk Ujk x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  let Bj (x : E) := fderiv ℝ B x (dirs j)
  have hBj : ContDiff ℝ ∞ Bj := (hB.fderiv_right (by simp)).clm_apply contDiff_const
  let A (ε : ℝ) : E → W := fun x =>
    fderiv ℝ (fun y => Bj y (mollify volume ρ ε U y)) x (dirs k) -
      ((fderiv ℝ Bj x (dirs k)) (U x) + Bj x (Uk x))
  let C (ε : ℝ) : E → W := fun x =>
    fderiv ℝ (fun y => B y (mollify volume ρ ε Uj y)) x (dirs k) -
      ((fderiv ℝ B x (dirs k)) (Uj x) + B x (Ujk x))
  have hA : Tendsto (fun ε => eLpNorm (A ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_partial_coefficient_mollify_sub k U Uk hUk hBj
      (hBc.fderiv_apply ℝ (dirs j)) hρ hc hn hm
  have hC : Tendsto (fun ε => eLpNorm (C ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_partial_coefficient_mollify_sub k Uj Ujk hUjk hB hBc hρ hc hn hm
  have hlim := hA.add hC
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu := contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have huj := contDiff_mollify volume hρ hc hε (Lp.memLp Uj)
  have he : (fun y => fderiv ℝ (fun z => B z (mollify volume ρ ε U z)) y (dirs j)) =
      (fun y => Bj y (mollify volume ρ ε U y) + B y (mollify volume ρ ε Uj y)) := by
    funext y
    rw [fderiv_clm_apply ((hB.differentiable (by simp)).differentiableAt)
      ((hu.differentiable (by simp)).differentiableAt)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_mollify_eq_mollify_weak_partial j U Uj hUj hρ hc hε]
    exact add_comm _ _
  have heq : (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (fun z => B z (mollify volume ρ ε U z)) y (dirs j))
        x (dirs k) - secondProduct j k B U Uj Uk Ujk x) = A ε + C ε := by
    funext x
    rw [he, fderiv_fun_add (((hBj.clm_apply hu).differentiable (by simp)) x)
      (((hB.clm_apply huj).differentiable (by simp)) x)]
    simp only [A, C, Bj, secondProduct, Pi.add_apply, add_apply]
    abel
  rw [heq]
  exact eLpNorm_add_le (by norm_num)

/-- Three successive genuine weak partial identities for the same kernel.
The rough input order is preserved exactly. -/
theorem third_partial_mollify_eq
    (i j k : Fin d) (U Ui Uij Uijk : Lp V 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui x)) (fun x => L (U x)) Set.univ)
    (hUi : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uij x)) (fun x => L (Ui x)) Set.univ)
    (hUij : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Uijk x)) (fun x => L (Uij x)) Set.univ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (fun z => fderiv ℝ
      (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) x (dirs k) =
      mollify volume ρ ε Uijk x := by
  have he : (fun z => fderiv ℝ
      (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) =
      mollify volume ρ ε Uij := funext fun z =>
    second_partial_mollify_eq i j U Ui Uij hU hUi hρ hc hε z
  rw [he]
  exact fderiv_mollify_eq_mollify_weak_partial k Uij Uijk hUij hρ hc hε x


/-- Every ordered third partial of the ACTUAL output of the same canonical
mollification converges to the given third weak RHS jet. Only third input jets
are required; classical commutation is used solely on smooth mollifications. -/
theorem tendsto_third_partial_firstOrder_mollify_sub
    (i j k : Fin d) (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E))
    (F1 : Fin d → Lp W 2 (volume : Measure E))
    (F2 : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (U2 r s x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r s t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U3 r s t x)) (fun x => L (U2 r s x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (F1 r x)) (fun x => L (F x)) Set.univ)
    (hF1 : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (F2 r s x)) (fun x => L (F1 r x)) Set.univ)
    (hF2 : ∀ r s t (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (F3 r s t x)) (fun x => L (F2 r s x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) x (dirs k)) -
        ⇑(F3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G, G1, G2, hG, _, hG2, hGweak, hG1weak⟩ :=
    exists_firstRhs_second_weak_jets i U U1 U2 U3 (F1 i) (F2 i) (F3 i)
      hU hU1 hU2 (hF1 i) (hF2 i) ha hac hb hbc
  have hwG : WeakEquation volume a b dirs (U1 i) G := by
    intro φ hφ hcφ
    rw [integral_congr_ae (hG.mono (fun x hx => congrArg (fun z => φ x • z) hx))]
    exact DifferentiatedWeakEquation.weakEquation_differentiated
      i U U1 F (F1 i) hU (hF i) ha hac hb hbc hw φ hφ hcφ
  let ai (r : Fin d) (x : E) : V →L[ℝ] W := fderiv ℝ (a r) x (dirs i)
  let bi (x : E) : V →L[ℝ] W := fderiv ℝ b x (dirs i)
  have hai (r : Fin d) : ContDiff ℝ ∞ (ai r) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hbi : ContDiff ℝ ∞ bi := (hb.fderiv_right (by simp)).clm_apply contDiff_const
  let A (ε : ℝ) : E → W :=
    (fun x => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder a b dirs (mollify volume ρ ε (U1 i))) y (dirs j)) x (dirs k)) - ⇑(G2 j k)
  let B (ε : ℝ) (r : Fin d) : E → W := fun x =>
    fderiv ℝ (fun y => fderiv ℝ (fun z => ai r z (mollify volume ρ ε (U1 r) z))
      y (dirs j)) x (dirs k) - secondProduct j k (ai r) (U1 r) (U2 r j) (U2 r k) (U3 r j k) x
  let C (ε : ℝ) : E → W := fun x =>
    fderiv ℝ (fun y => fderiv ℝ (fun z => bi z (mollify volume ρ ε U z))
      y (dirs j)) x (dirs k) - secondProduct j k bi U (U1 j) (U1 k) (U2 j k) x
  have hA : Tendsto (fun ε => eLpNorm (A ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_second_partial_firstOrder_mollify_sub j k (U1 i) (U2 i) (U3 i) G (G1 j) (G2 j k)
      (hU1 i) (hU2 i) (hGweak j) (hG1weak j k) ha hac hb hbc hwG hρ hc hn hm
  have hB (r : Fin d) : Tendsto (fun ε => eLpNorm (B ε r) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_second_partial_coefficient_mollify_sub j k (U1 r) (U2 r j) (U2 r k) (U3 r j k)
      (hU1 r j) (hU1 r k) (hU2 r j k) (hai r) ((hac r).fderiv_apply ℝ (dirs i)) hρ hc hn hm
  have hC : Tendsto (fun ε => eLpNorm (C ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_second_partial_coefficient_mollify_sub j k U (U1 j) (U1 k) (U2 j k)
      (hU j) (hU k) (hU1 j k) hbi (hbc.fderiv_apply ℝ (dirs i)) hρ hc hn hm
  have hsum : Tendsto (fun ε => ∑ r, eLpNorm (B ε r) 2 volume) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun r _ => hB r)
  have hlim := (hA.add hsum).add hC
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu := contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have hur (r : Fin d) := contDiff_mollify volume hρ hc hε (Lp.memLp (U1 r))
  have hjet (r : Fin d) : (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs r)) =
      mollify volume ρ ε (U1 r) := funext fun y =>
    fderiv_mollify_eq_mollify_weak_partial r U (U1 r) (hU r) hρ hc hε y
  have hPi : ContDiff ℝ ∞ (firstOrder a b dirs (mollify volume ρ ε (U1 i))) := by
    apply ContDiff.add
    · apply ContDiff.sum
      intro r _
      exact (ha r).clm_apply (((hur i).fderiv_right (by simp)).clm_apply contDiff_const)
    · exact hb.clm_apply (hur i)
  have hprod (r : Fin d) : ContDiff ℝ ∞
      (fun y => ai r y (mollify volume ρ ε (U1 r) y)) := (hai r).clm_apply (hur r)
  have hprodB : ContDiff ℝ ∞ (fun y => bi y (mollify volume ρ ε U y)) := hbi.clm_apply hu
  have he : (fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs i)) =
      (fun x => firstOrder a b dirs (mollify volume ρ ε (U1 i)) x +
        (∑ r, ai r x (mollify volume ρ ε (U1 r) x)) + bi x (mollify volume ρ ε U x)) := by
    funext x
    rw [derivative_firstOrder a b dirs
      (fun r => (ha r).differentiable (by simp) x)
      (hb.differentiable (by simp) x) hu.contDiffAt (dirs i), hjet i]
    simp_rw [fderiv_mollify_eq_mollify_weak_partial _ U _ (hU _) hρ hc hε]
    rfl
  have hclass (x : E) :
      fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) x (dirs k) =
      fderiv ℝ (fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε (U1 i)))
        y (dirs j)) x (dirs k) +
        (∑ r, fderiv ℝ (fun y => fderiv ℝ (fun z => ai r z (mollify volume ρ ε (U1 r) z))
          y (dirs j)) x (dirs k)) +
        fderiv ℝ (fun y => fderiv ℝ (fun z => bi z (mollify volume ρ ε U z))
          y (dirs j)) x (dirs k) := by
    rw [he]
    exact second_partial_add_sum hPi hprod hprodB (dirs j) (dirs k) x
  have heq : ((fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
      (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) x (dirs k)) -
        ⇑(F3 i j k)) =ᵐ[volume] A ε + (∑ r, B ε r) + C ε := by
    filter_upwards [hG2 j k] with x hx
    simp only [A, B, C, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rw [hclass, hx]
    simp only [firstRhsSecondPartial, ai, bi, Finset.sum_sub_distrib]
    abel
  rw [eLpNorm_congr_ae heq]
  exact (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans
      (add_le_add (add_le_add le_rfl (eLpNorm_sum_le (by norm_num))) le_rfl))


/-- All eight families converge for the SAME canonical input and its ACTUAL
first-order output, through ordered third derivatives. -/
theorem tendsto_h3_graph_mollify
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E))
    (F1 : Fin d → Lp W 2 (volume : Measure E))
    (F2 : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (U2 r s x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r s t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U3 r s t x)) (fun x => L (U2 r s x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (F1 r x)) (fun x => L (F x)) Set.univ)
    (hF1 : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (F2 r s x)) (fun x => L (F1 r x)) Set.univ)
    (hF2 : ∀ r s t (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (F3 r s t x)) (fun x => L (F2 r s x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x (dirs i)) - ⇑(U1 i)) 2 volume)
      (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))
        x (dirs j)) - ⇑(U2 i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun z => fderiv ℝ
        (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) x (dirs k)) -
        ⇑(U3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) x (dirs i)) - ⇑(F1 i))
        2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) x (dirs j)) - ⇑(F2 i j))
      2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
        (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) z (dirs j)) x (dirs k)) -
        ⇑(F3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hbase := tendsto_h2_graph_mollify U U1 U2 F F1 F2 hU hU1 hF hF1 ha hac hb hbc hw hρ hc hn hm
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_,
    hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2, ?_⟩
  · intro i j k
    apply (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm (U3 i j k) (Lp.memLp (U3 i j k))).congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simp_rw [third_partial_mollify_eq i j k U (U1 i) (U2 i j) (U3 i j k)
      (hU i) (hU1 i j) (hU2 i j k) hρ hc hε]
  · intro i j k
    exact tendsto_third_partial_firstOrder_mollify_sub i j k U U1 U2 U3 F F1 F2 F3
      hU hU1 hU2 hF hF1 hF2 ha hac hb hbc hw hρ hc hn hm

end IndexTheory.Index.H3GraphMollifier
