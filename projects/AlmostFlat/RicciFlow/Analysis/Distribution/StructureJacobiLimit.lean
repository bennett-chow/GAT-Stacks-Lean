/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.BilinearStructure
import RicciFlow.Analysis.Distribution.DivergenceLimit
import RicciFlow.Topology.UniformSpace.LocallyUniformComposition
import Mathlib.Data.Fin.VecNotation

/-! # Jacobi is proved from the actual limiting structure equation

The approximating coframes are C2, but no bounds or convergence of their second
derivatives are required. Their actual antisymmetric first derivatives converge
to the displayed bilinear expression. The closedness identity and integration
by parts then force Jacobi. Surjectivity at one point transfers the identity to
the entire coefficient space; no Lie structure is assumed at any stage.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff BigOperators
namespace ContinuousLinearMap
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Locally uniform convergence of C2 one-forms and of their actual
antisymmetric derivatives proves Jacobi for a fixed skew bilinear structure
tensor, provided the limiting one-form is onto at one point. -/
theorem cyclic_jacobi_of_locally_uniform_structure_limit
    (B : E →L[ℝ] E →L[ℝ] E) (hskew : ∀ a b, B a b = -B b a)
    {U : Set P} (hU : IsOpen U)
    {omega : ℕ → P → P →L[ℝ] E} {omegaLim : P → P →L[ℝ] E}
    (homega : ∀ n, ContDiffOn ℝ 2 (omega n) U)
    (homegaLim : TendstoLocallyUniformlyOn omega omegaLim atTop U)
    (hdLim : ∀ u v, TendstoLocallyUniformlyOn
      (fun n x => fderiv ℝ (omega n) x u v - fderiv ℝ (omega n) x v u)
      (fun x => -B (omegaLim x u) (omegaLim x v)) atTop U)
    {x : P} (hx : x ∈ U) (honto : Function.Surjective (omegaLim x)) :
    ∀ a b c : E, B (B a b) c + B (B b c) a + B (B c a) b = 0 := by
  intro a b c
  obtain ⟨u, rfl⟩ := honto a
  obtain ⟨v, rfl⟩ := honto b
  obtain ⟨w, rfl⟩ := honto c
  let d (n : ℕ) (y u v : P) :=
    fderiv ℝ (omega n) y u v - fderiv ℝ (omega n) y v u
  let e (n : ℕ) (u v : P) (y : P) :=
    d n y u v + B (omega n y u) (omega n y v)
  let j (n : ℕ) (y : P) :=
    B (d n y u v) (omega n y w) + B (d n y v w) (omega n y u) +
      B (d n y w u) (omega n y v)
  let J (y : P) :=
    B (B (omegaLim y u) (omegaLim y v)) (omegaLim y w) +
      B (B (omegaLim y v) (omegaLim y w)) (omegaLim y u) +
      B (B (omegaLim y w) (omegaLim y u)) (omegaLim y v)
  have hc : ContinuousOn omegaLim U :=
    homegaLim.continuousOn (Eventually.of_forall (fun n => (homega n).continuousOn)).frequently
  have hdc (a b : P) : ContinuousOn (fun y => -B (omegaLim y a) (omegaLim y b)) U := by
    fun_prop
  have hd1 (n) : ContDiffOn ℝ 1 (fderiv ℝ (omega n)) U :=
    (homega n).fderiv_of_isOpen hU (by norm_num)
  have hcoeff (n) (a b : P) : ContDiffOn ℝ 1
      (fun y => fderiv ℝ (omega n) y a b) U :=
    ((hd1 n).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hd (n) (a b : P) : ContDiffOn ℝ 1 (fun y => d n y a b) U :=
    (hcoeff n a b).sub (hcoeff n b a)
  have hb (n) (a b : P) : ContDiffOn ℝ 1 (fun y => B (omega n y a) (omega n y b)) U := by
    have hn : ContDiffOn ℝ 1 (omega n) U := (homega n).of_le (by norm_num)
    exact (contDiffOn_const.clm_apply (hn.clm_apply contDiffOn_const)).clm_apply
      (hn.clm_apply contDiffOn_const)
  have he (n) (a b : P) : ContDiffOn ℝ 1 (e n a b) U := (hd n a b).add (hb n a b)
  have heLim (a b : P) : TendstoLocallyUniformlyOn (fun n => e n a b) (fun _ => 0) atTop U := by
    let N : E × (P →L[ℝ] E) → E := fun z => z.1 + B (z.2 a) (z.2 b)
    have hN : Continuous N := by unfold N; fun_prop
    simpa only [N, neg_add_cancel] using
      ((hdLim a b).prodMk homegaLim).continuous_comp ((hdc a b).prodMk hc) hN
  have hjLim : TendstoLocallyUniformlyOn j (fun y => -J y) atTop U := by
    let N : (((P →L[ℝ] E) × E) × E) × E → E := fun z =>
      B z.1.1.2 (z.1.1.1 w) + B z.1.2 (z.1.1.1 u) + B z.2 (z.1.1.1 v)
    have hN : Continuous N := by unfold N; fun_prop
    have hh :=
      (((homegaLim.prodMk (hdLim u v)).prodMk (hdLim v w)).prodMk (hdLim w u)).continuous_comp
        (((hc.prodMk (hdc u v)).prodMk (hdc v w)).prodMk (hdc w u)) hN
    exact hh.congr_right (fun y _ => by
      dsimp only [N, J]
      simp only [map_neg, neg_apply]
      abel)
  have hcycle (n) (y : P) (hy : y ∈ U) :
      fderiv ℝ (e n v w) y u + fderiv ℝ (e n w u) y v + fderiv ℝ (e n u v) y w = j n y := by
    have hn := (homega n).contDiffAt (hU.mem_nhds hy)
    have hda (a b : P) := (hd n a b).differentiableOn_one.differentiableAt (hU.mem_nhds hy)
    have hba (a b : P) := (hb n a b).differentiableOn_one.differentiableAt (hU.mem_nhds hy)
    have hz := hn.fderiv_alternating_cyclic u v w
    have hB := (hn.differentiableAt (by norm_num)).fderiv_bilinear_cyclic B hskew u v w
    dsimp only [e]
    rw [fderiv_fun_add (hda v w) (hba v w), fderiv_fun_add (hda w u) (hba w u),
      fderiv_fun_add (hda u v) (hba u v)]
    simp only [add_apply]
    change (fderiv ℝ (fun z => d n z v w) y u + _) +
      (fderiv ℝ (fun z => d n z w u) y v + _) +
      (fderiv ℝ (fun z => d n z u v) y w + _) = _
    calc
      _ = (fderiv ℝ (fun z => d n z v w) y u +
          fderiv ℝ (fun z => d n z w u) y v + fderiv ℝ (fun z => d n z u v) y w) +
        (fderiv ℝ (fun z => B (omega n z v) (omega n z w)) y u +
          fderiv ℝ (fun z => B (omega n z w) (omega n z u)) y v +
          fderiv ℝ (fun z => B (omega n z u) (omega n z v)) y w) := by abel
      _ = j n y := by rw [show _ = (0 : E) from hz, zero_add, hB]
  let V : Fin 3 → P := ![u, v, w]
  let f : ℕ → Fin 3 → P → E := fun n => ![e n v w, e n w u, e n u v]
  have hf (n) (i : Fin 3) : ContDiffOn ℝ 1 (f n i) U := by
    fin_cases i <;> exact he n _ _
  have hfLim (i : Fin 3) : TendstoLocallyUniformlyOn (fun n => f n i) (fun _ => 0) atTop U := by
    fin_cases i <;> exact heLim _ _
  have hsource : TendstoLocallyUniformlyOn
      (fun n y => ∑ i, fderiv ℝ (f n i) y (V i)) (fun y => -J y) atTop U := by
    apply hjLim.congr
    intro n y hy
    simpa [f, V, Fin.sum_univ_three] using (hcycle n y hy).symm
  have hz := MeasureTheory.eq_zero_of_locally_uniform_divergence_limit hU V hf hfLim hsource x hx
  exact neg_eq_zero.mp hz

end ContinuousLinearMap
