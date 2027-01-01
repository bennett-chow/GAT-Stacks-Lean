import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Lifts
import DifferentialGeometry.Topology.Manifold.Diffeomorph.InverseFamily

/-! Smooth isotopies of attaching diffeomorphisms, with smooth inverse families. -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [TopologicalSpace N]
  [ChartedSpace V N]

/-- Smooth isotopy between diffeomorphisms of two fixed link manifolds. -/
def SmoothlyIsotopic (f g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop :=
  ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, H 0 = f ∧ H 1 = g ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => (H p.1).symm p.2)

theorem SmoothlyIsotopic.refl (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : SmoothlyIsotopic f f :=
  ⟨fun _ => f,rfl,rfl,f.contMDiff.comp contMDiff_snd,f.symm.contMDiff.comp contMDiff_snd⟩

theorem SmoothlyIsotopic.trans {f g h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (H : SmoothlyIsotopic f g) (J : SmoothlyIsotopic g h) : SmoothlyIsotopic f h := by
  obtain ⟨P,hP₀,hP₁,hP,hPi⟩ := H
  obtain ⟨T,hT₀,hT₁,hT,hTi⟩ := J
  let F (r : ℝ) := ((P r).trans g.symm).trans (T r)
  refine ⟨F,?_,?_,?_,?_⟩
  · ext x
    change T 0 (g.symm (P 0 x)) = f x
    rw [hT₀,hP₀,g.apply_symm_apply]
  · ext x
    change T 1 (g.symm (P 1 x)) = h x
    rw [hT₁,hP₁,g.symm_apply_apply]
  · exact hT.comp (contMDiff_fst.prodMk (g.symm.contMDiff.comp hP))
  · exact hPi.comp (contMDiff_fst.prodMk (g.contMDiff.comp hTi))

theorem SmoothlyIsotopic.symm {f g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (H : SmoothlyIsotopic f g) : SmoothlyIsotopic g f := by
  obtain ⟨P,hP₀,hP₁,hP,hPi⟩ := H
  refine ⟨fun t => P (1-t),by simpa using hP₁,by simpa using hP₀,?_,?_⟩
  · exact hP.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)
  · exact hPi.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)

end DifferentialGeometry.FourManifold
