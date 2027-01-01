import IndexTheory.Index.H3GraphMollifier
import IndexTheory.Index.FirstDifferentiatedRhsThirdJets

/-! Ordered fourth jets of the same canonical graph mollification. No fifth
weak input jet, mixed-order rough symmetry or graph-convergence premise. -/
noncomputable section
namespace IndexTheory.Index.H4GraphMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification L2ApproximateIdentity WeakMollifier
open FirstOrderSmoothCommutator H2GraphMollifier FirstDifferentiatedRhsSecondJets
open SecondDifferentiatedWeakEquation H3GraphMollifier FirstDifferentiatedRhsThirdJets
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
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdg (r : ι) : ContDiff ℝ ∞ (fun y => fderiv ℝ (g r) y v) :=
    ((hg r).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdh : ContDiff ℝ ∞ (fun y => fderiv ℝ h y v) :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdgs : ContDiff ℝ ∞ (fun y => ∑ r, fderiv ℝ (g r) y v) :=
    ContDiff.sum (fun r _ => hdg r)
  rw [he, fderiv_fun_add (((hdf.add hdgs).differentiable (by simp)) x)
    ((hdh.differentiable (by simp)) x),
    fderiv_fun_add ((hdf.differentiable (by simp)) x) ((hdgs.differentiable (by simp)) x),
    fderiv_fun_sum (u := Finset.univ) (fun r _ => (hdg r).differentiable (by simp) x)]
  simp only [add_apply, sum_apply]


omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem third_partial_add_sum {ι : Type*} [Fintype ι]
    {f h : E → W} {g : ι → E → W}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ r, ContDiff ℝ ∞ (g r)) (hh : ContDiff ℝ ∞ h)
    (v w t x : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
      (fun q => f q + (∑ r, g r q) + h q) y v) z w) x t =
      fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ f y v) z w) x t +
      (∑ r, fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ (g r) y v) z w) x t) +
      fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ h y v) z w) x t := by
  have he : (fun z => fderiv ℝ (fun y => fderiv ℝ
      (fun q => f q + (∑ r, g r q) + h q) y v) z w) =
      (fun z => fderiv ℝ (fun y => fderiv ℝ f y v) z w +
        (∑ r, fderiv ℝ (fun y => fderiv ℝ (g r) y v) z w) +
        fderiv ℝ (fun y => fderiv ℝ h y v) z w) :=
    funext fun z => second_partial_add_sum hf hg hh v w z
  have hdf : ContDiff ℝ ∞ (fun z => fderiv ℝ (fun y => fderiv ℝ f y v) z w) :=
    (((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdg (r : ι) : ContDiff ℝ ∞
      (fun z => fderiv ℝ (fun y => fderiv ℝ (g r) y v) z w) :=
    ((((hg r).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdh : ContDiff ℝ ∞ (fun z => fderiv ℝ (fun y => fderiv ℝ h y v) z w) :=
    (((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdgs := ContDiff.sum (s := Finset.univ) (fun r _ => hdg r)
  rw [he, fderiv_fun_add (((hdf.add hdgs).differentiable (by simp)) x)
    ((hdh.differentiable (by simp)) x),
    fderiv_fun_add ((hdf.differentiable (by simp)) x) ((hdgs.differentiable (by simp)) x),
    fderiv_fun_sum (u := Finset.univ) (fun r _ => (hdg r).differentiable (by simp) x)]
  simp only [add_apply, sum_apply]

omit [FiniteDimensional ℝ W] in
/-- Third derivatives of a fixed compact smooth coefficient times the same
mollified input converge to the eight ordered product terms. -/
theorem tendsto_third_partial_coefficient_mollify_sub
    (j k l : Fin d) (U Uj Uk Ul Ujk Ujl Ukl Ujkl : Lp V 2 (volume : Measure E))
    (hUj : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj x)) (fun x => L (U x)) Set.univ)
    (hUk : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Uk x)) (fun x => L (U x)) Set.univ)
    (hUl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ul x)) (fun x => L (U x)) Set.univ)
    (hUjk : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Ujk x)) (fun x => L (Uj x)) Set.univ)
    (hUjl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ujl x)) (fun x => L (Uj x)) Set.univ)
    (hUkl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ukl x)) (fun x => L (Uk x)) Set.univ)
    (hUjkl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ujkl x)) (fun x => L (Ujk x)) Set.univ)
    {B : E → V →L[ℝ] W} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (fun x =>
      fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
        (fun q => B q (mollify volume ρ ε U q)) y (dirs j)) z (dirs k)) x (dirs l) -
        thirdProduct j k l B U Uj Uk Ul Ujk Ujl Ukl Ujkl x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  let Bj (x : E) := fderiv ℝ B x (dirs j)
  have hBj : ContDiff ℝ ∞ Bj := (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let A (ε : ℝ) : E → W := fun x =>
    fderiv ℝ (fun y => fderiv ℝ (fun z => Bj z (mollify volume ρ ε U z))
      y (dirs k)) x (dirs l) - secondProduct k l Bj U Uk Ul Ukl x
  let C (ε : ℝ) : E → W := fun x =>
    fderiv ℝ (fun y => fderiv ℝ (fun z => B z (mollify volume ρ ε Uj z))
      y (dirs k)) x (dirs l) - secondProduct k l B Uj Ujk Ujl Ujkl x
  have hA : Tendsto (fun ε => eLpNorm (A ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_second_partial_coefficient_mollify_sub k l U Uk Ul Ukl hUk hUl hUkl hBj
      (hBc.fderiv_apply ℝ (dirs j)) hρ hc hn hm
  have hC : Tendsto (fun ε => eLpNorm (C ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_second_partial_coefficient_mollify_sub k l Uj Ujk Ujl Ujkl hUjk hUjl hUjkl
      hB hBc hρ hc hn hm
  have hlim := hA.add hC
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu := contDiff_mollify volume hρ hc hε (Lp.memLp U)
  have huj := contDiff_mollify volume hρ hc hε (Lp.memLp Uj)
  have hprod := hBj.clm_apply hu
  have hprodj := hB.clm_apply huj
  have he : (fun y => fderiv ℝ (fun z => B z (mollify volume ρ ε U z)) y (dirs j)) =
      (fun y => Bj y (mollify volume ρ ε U y) + B y (mollify volume ρ ε Uj y)) := by
    funext y
    rw [fderiv_clm_apply ((hB.differentiable (by simp)).differentiableAt)
      ((hu.differentiable (by simp)).differentiableAt)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_mollify_eq_mollify_weak_partial j U Uj hUj hρ hc hε]
    exact add_comm _ _
  have hd : (fun y => fderiv ℝ
      (fun z => Bj z (mollify volume ρ ε U z) + B z (mollify volume ρ ε Uj z)) y (dirs k)) =
      (fun y => fderiv ℝ (fun z => Bj z (mollify volume ρ ε U z)) y (dirs k) +
        fderiv ℝ (fun z => B z (mollify volume ρ ε Uj z)) y (dirs k)) := by
    funext y
    rw [fderiv_fun_add (hprod.differentiable (by simp) y) (hprodj.differentiable (by simp) y)]
    rfl
  have heq : (fun x => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ
      (fun q => B q (mollify volume ρ ε U q)) y (dirs j)) z (dirs k)) x (dirs l) -
      thirdProduct j k l B U Uj Uk Ul Ujk Ujl Ukl Ujkl x) = A ε + C ε := by
    funext x
    rw [he, hd, fderiv_fun_add
      ((((hprod.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)) x)
      ((((hprodj.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)) x)]
    simp only [A, C, Bj, thirdProduct, Pi.add_apply, add_apply]
    abel
  rw [heq]
  exact eLpNorm_add_le (by norm_num)

/-- Four genuine weak links identify the fourth classical derivative of the
same mollification. No rough mixed derivatives are interchanged. -/
theorem fourth_partial_mollify_eq
    (i j k l : Fin d) (U Ui Uij Uijk Uijkl : Lp V 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ui x)) (fun x => L (U x)) Set.univ)
    (hUi : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uij x)) (fun x => L (Ui x)) Set.univ)
    (hUij : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Uijk x)) (fun x => L (Uij x)) Set.univ)
    (hUijk : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Uijkl x)) (fun x => L (Uijk x)) Set.univ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ
      (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) t (dirs k)) x (dirs l) =
      mollify volume ρ ε Uijkl x := by
  have he : (fun t => fderiv ℝ (fun z => fderiv ℝ
      (fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) z (dirs j)) t (dirs k)) =
      mollify volume ρ ε Uijk := funext fun t =>
    third_partial_mollify_eq i j k U Ui Uij Uijk hU hUi hUij hρ hc hε t
  rw [he]
  exact fderiv_mollify_eq_mollify_weak_partial l Uijk Uijkl hUijk hρ hc hε x

/-- Ordered fourth output jets converge for the same canonical mollification.
Only input/output weak jets through order four are used. -/
theorem tendsto_fourth_partial_firstOrder_mollify_sub
    (i j k l : Fin d) (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E))
    (F1 : Fin d → Lp W 2 (volume : Measure E))
    (F2 : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F4 : Fin d → Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (U2 r s x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r s t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U3 r s t x)) (fun x => L (U2 r s x)) Set.univ)
    (hU3 : ∀ r s t v (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv v
      (fun x => L (U4 r s t v x)) (fun x => L (U3 r s t x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (F1 r x)) (fun x => L (F x)) Set.univ)
    (hF1 : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (F2 r s x)) (fun x => L (F1 r x)) Set.univ)
    (hF2 : ∀ r s t (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (F3 r s t x)) (fun x => L (F2 r s x)) Set.univ)
    (hF3 : ∀ r s t v (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv v
      (fun x => L (F4 r s t v x)) (fun x => L (F3 r s t x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm ((fun t => fderiv ℝ ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j))) q (dirs k))) t (dirs l)) - ⇑(F4 i j k l)) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G, G1, G2, G3, hG, _, _, hG3, hGweak, hG1weak, hG2weak⟩ :=
    exists_firstRhs_third_weak_jets i U U1 U2 U3 U4 (F1 i) (F2 i) (F3 i) (F4 i)
      hU hU1 hU2 hU3 (hF1 i) (hF2 i) (hF3 i) ha hac hb hbc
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
  let A (ε : ℝ) : E → W := (fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε (U1 i))) y (dirs j))) z (dirs k))) q (dirs l)) - ⇑(G3 j k l)
  let B (ε : ℝ) (r : Fin d) : E → W := fun x =>
    ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (fun q => ai r q (mollify volume ρ ε (U1 r) q)) y (dirs j))) z (dirs k))) q (dirs l))) x - thirdProduct j k l (ai r) (U1 r) (U2 r j) (U2 r k) (U2 r l)
      (U3 r j k) (U3 r j l) (U3 r k l) (U4 r j k l) x
  let C (ε : ℝ) : E → W := fun x =>
    ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (fun q => bi q (mollify volume ρ ε U q)) y (dirs j))) z (dirs k))) q (dirs l))) x - thirdProduct j k l bi U (U1 j) (U1 k) (U1 l)
      (U2 j k) (U2 j l) (U2 k l) (U3 j k l) x
  have hA : Tendsto (fun ε => eLpNorm (A ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_third_partial_firstOrder_mollify_sub j k l
      (U1 i) (U2 i) (U3 i) (U4 i) G G1 G2 G3
      (hU1 i) (hU2 i) (hU3 i) hGweak hG1weak hG2weak ha hac hb hbc hwG hρ hc hn hm
  have hB (r : Fin d) : Tendsto (fun ε => eLpNorm (B ε r) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_third_partial_coefficient_mollify_sub j k l
      (U1 r) (U2 r j) (U2 r k) (U2 r l) (U3 r j k) (U3 r j l) (U3 r k l) (U4 r j k l)
      (hU1 r j) (hU1 r k) (hU1 r l) (hU2 r j k) (hU2 r j l) (hU2 r k l) (hU3 r j k l)
      (hai r) ((hac r).fderiv_apply ℝ (dirs i)) hρ hc hn hm
  have hC : Tendsto (fun ε => eLpNorm (C ε) 2 volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_third_partial_coefficient_mollify_sub j k l
      U (U1 j) (U1 k) (U1 l) (U2 j k) (U2 j l) (U2 k l) (U3 j k l)
      (hU j) (hU k) (hU l) (hU1 j k) (hU1 j l) (hU1 k l) (hU2 j k l)
      hbi (hbc.fderiv_apply ℝ (dirs i)) hρ hc hn hm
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
  have hclass (x : E) : ((fun t => fderiv ℝ ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j))) q (dirs k))) t (dirs l))) x = ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε (U1 i))) y (dirs j))) z (dirs k))) q (dirs l))) x +
      (∑ r, ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (fun q => ai r q (mollify volume ρ ε (U1 r) q)) y (dirs j))) z (dirs k))) q (dirs l))) x) + ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (fun q => bi q (mollify volume ρ ε U q)) y (dirs j))) z (dirs k))) q (dirs l))) x := by
    rw [he]
    exact third_partial_add_sum hPi hprod hprodB (dirs j) (dirs k) (dirs l) x
  have heq : ((fun t => fderiv ℝ ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j))) q (dirs k))) t (dirs l)) - ⇑(F4 i j k l)) =ᵐ[volume] A ε + (∑ r, B ε r) + C ε := by
    filter_upwards [hG3 j k l] with x hx
    simp only [A, B, C, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    have hclassx := hclass x
    dsimp only at hclassx
    rw [hclassx, hx]
    simp only [firstRhsThirdPartial, ai, bi, Finset.sum_sub_distrib]
    abel
  rw [eLpNorm_congr_ae heq]
  exact (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add (eLpNorm_add_le (by norm_num)) le_rfl).trans
      (add_le_add (add_le_add le_rfl (eLpNorm_sum_le (by norm_num))) le_rfl))

/-- Ten value-through-fourth families for ONE mollified input and its actual
first-order output. All rough jets keep their supplied order. -/
theorem tendsto_h4_graph_mollify
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F : Lp W 2 (volume : Measure E))
    (F1 : Fin d → Lp W 2 (volume : Measure E))
    (F2 : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (F4 : Fin d → Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (U2 r s x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r s t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U3 r s t x)) (fun x => L (U2 r s x)) Set.univ)
    (hU3 : ∀ r s t v (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv v
      (fun x => L (U4 r s t v x)) (fun x => L (U3 r s t x)) Set.univ)
    (hF : ∀ r (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (F1 r x)) (fun x => L (F x)) Set.univ)
    (hF1 : ∀ r s (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (F2 r s x)) (fun x => L (F1 r x)) Set.univ)
    (hF2 : ∀ r s t (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (F3 r s t x)) (fun x => L (F2 r s x)) Set.univ)
    (hF3 : ∀ r s t v (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv v
      (fun x => L (F4 r s t v x)) (fun x => L (F3 r s t x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i)) - ⇑(U1 i)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm ((fun z => fderiv ℝ ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))) z (dirs j)) - ⇑(U2 i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))) z (dirs j))) q (dirs k)) - ⇑(U3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k l, Tendsto (fun ε : ℝ => eLpNorm ((fun t => fderiv ℝ ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (mollify volume ρ ε U) y (dirs i))) z (dirs j))) q (dirs k))) t (dirs l)) - ⇑(U4 i j k l)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε : ℝ => eLpNorm (firstOrder a b dirs (mollify volume ρ ε U) - ⇑F) 2 volume) (𝓝[>] 0) (𝓝 0) ∧
    (∀ i, Tendsto (fun ε : ℝ => eLpNorm ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i)) - ⇑(F1 i)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j, Tendsto (fun ε : ℝ => eLpNorm ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j)) - ⇑(F2 i j)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k, Tendsto (fun ε : ℝ => eLpNorm ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j))) q (dirs k)) - ⇑(F3 i j k)) 2 volume) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i j k l, Tendsto (fun ε : ℝ => eLpNorm ((fun t => fderiv ℝ ((fun q => fderiv ℝ ((fun z => fderiv ℝ ((fun y => fderiv ℝ (firstOrder a b dirs (mollify volume ρ ε U)) y (dirs i))) z (dirs j))) q (dirs k))) t (dirs l)) - ⇑(F4 i j k l)) 2 volume) (𝓝[>] 0) (𝓝 0)) := by
  have hbase := tendsto_h3_graph_mollify U U1 U2 U3 F F1 F2 F3
    hU hU1 hU2 hF hF1 hF2 ha hac hb hbc hw hρ hc hn hm
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, ?_,
    hbase.2.2.2.2.1, hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2, ?_⟩
  · intro i j k l
    apply (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm
      (U4 i j k l) (Lp.memLp (U4 i j k l))).congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    simp_rw [fourth_partial_mollify_eq i j k l U (U1 i) (U2 i j) (U3 i j k) (U4 i j k l)
      (hU i) (hU1 i j) (hU2 i j k) (hU3 i j k l) hρ hc hε]
  · intro i j k l
    exact tendsto_fourth_partial_firstOrder_mollify_sub i j k l U U1 U2 U3 U4 F F1 F2 F3 F4
      hU hU1 hU2 hU3 hF hF1 hF2 hF3 ha hac hb hbc hw hρ hc hn hm

end IndexTheory.Index.H4GraphMollifier
