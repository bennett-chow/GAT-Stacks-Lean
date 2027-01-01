import Continuation.DiracRadialIntegral.RadialSmoothness
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Radial integration with a manifold parameter on an open fiberwise radial domain. -/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace MeasureTheory

theorem contMDiffOn_radialIntegral_joint
    {EP E F : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [IP.Boundaryless] {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    (n : ℕ∞) [IsManifold IP n P] (k : ℕ) {D : Set (P × E)} (hD : IsOpen D)
    (hstar : ∀ p ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, (p.1, r • p.2) ∈ D)
    {f : P → E → F}
    (hf : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n (Function.uncurry f) D) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n
      (fun p : P × E => radialIntegral k (f p.1) p.2) D := by
  intro z hz
  let e := extChartAt IP z.1
  let C : Set (EP × E) := e.target ×ˢ univ
  let A : EP × E → P × E := fun w => (e.symm w.1, w.2)
  let V : Set (EP × E) := C ∩ A ⁻¹' D
  have hC : IsOpen C := (isOpen_extChartAt_target z.1).prod isOpen_univ
  have hleft : ContMDiffOn (𝓘(ℝ, EP).prod 𝓘(ℝ, E)) IP n
      (fun w : EP × E => e.symm w.1) C :=
    (contMDiffOn_extChartAt_symm (I := IP) z.1).comp contMDiffOn_fst
      (fun _ hw => hw.1)
  have hA : ContMDiffOn (𝓘(ℝ, EP).prod 𝓘(ℝ, E)) (IP.prod 𝓘(ℝ, E)) n A C :=
    hleft.prodMk contMDiffOn_snd
  have hV : IsOpen V := hA.continuousOn.isOpen_inter_preimage hC hD
  have hcoord : ContMDiffOn (𝓘(ℝ, EP).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n
      (fun w : EP × E => f (e.symm w.1) w.2) V :=
    hf.comp (hA.mono inter_subset_left) (fun _ hw => hw.2)
  have hcoord' : ContMDiffOn 𝓘(ℝ, EP × E) 𝓘(ℝ, F) n
      (fun w : EP × E => f (e.symm w.1) w.2) V := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcoord
  have hint := contDiffOn_radialIntegral_joint n k hV
    (fun p hp r hr => ⟨⟨hp.1.1, mem_univ _⟩, hstar (A p) hp.2 r hr⟩)
    (f := fun p v => f (e.symm p) v) hcoord'.contDiffOn
  let W : Set (P × E) := D ∩ Prod.fst ⁻¹' e.source
  have hW : IsOpen W := hD.inter ((isOpen_extChartAt_source z.1).preimage continuous_fst)
  have hzW : z ∈ W := ⟨hz, mem_extChartAt_source z.1⟩
  have harg : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, EP × E) n
      (fun w : P × E => (e w.1, w.2)) W := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((contMDiffOn_extChartAt (I := IP) (x := z.1)).comp contMDiffOn_fst
      (fun w hw => by simpa only [e, mem_preimage, extChartAt_source] using hw.2)).prodMk
        contMDiffOn_snd
  have hmaps : MapsTo (fun w : P × E => (e w.1, w.2)) W V := by
    intro w hw
    refine ⟨⟨e.map_source hw.2, mem_univ _⟩, ?_⟩
    change (e.symm (e w.1), w.2) ∈ D
    rw [e.left_inv hw.2]
    exact hw.1
  have hresult := hint.contMDiffOn.comp harg hmaps
  have hfinal : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) n
      (fun w : P × E => radialIntegral k (f w.1) w.2) W := by
    apply hresult.congr
    intro w hw
    simp only [Function.comp_apply, e.left_inv hw.2]
  exact (hfinal.contMDiffAt (hW.mem_nhds hzW)).contMDiffWithinAt

end MeasureTheory
