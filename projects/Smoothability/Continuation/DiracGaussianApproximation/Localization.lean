import Continuation.DiracGaussianApproximation.Polynomial
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Genuine compactly supported chart pullbacks, including their zero extension. -/
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace GaussianFourier
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance modelBorel : MeasurableSpace V := borel V
private local instance modelBorelSpace : BorelSpace V := ⟨rfl⟩
variable {M E : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compactly supported coefficient inside the chart has a continuous integrable weighted
pullback, extended by zero on the actual complement of the chart source. -/
theorem continuous_integrable_chart_pullback
    (e : OpenPartialHomeomorph V M) (J : V → ℝ) (hJ : ContinuousOn J e.source)
    (g : M → E) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ e.target) :
    Continuous (e.source.indicator (fun v => J v • g (e v))) ∧
      HasCompactSupport (e.source.indicator (fun v => J v • g (e v))) ∧
      Integrable (e.source.indicator (fun v => J v • g (e v))) := by
  classical
  let f := e.source.indicator (fun v => J v • g (e v))
  let K := e.symm '' tsupport g
  have hK : IsCompact K := hgc.image_of_continuousOn (e.continuousOn_symm.mono hgs)
  have hKS : K ⊆ e.source := by
    rintro v ⟨y, hy, rfl⟩
    exact e.map_target (hgs hy)
  have hsupp : Function.support f ⊆ K := by
    intro v hv
    have hvS : v ∈ e.source := by
      by_contra h
      exact hv (indicator_of_notMem h _)
    have hgv : g (e v) ≠ 0 := by
      intro h
      apply hv
      simp only [f, indicator_of_mem hvS, h, smul_zero]
    exact ⟨e v, subset_tsupport g hgv, e.left_inv hvS⟩
  have hfc : HasCompactSupport f :=
    hK.of_isClosed_subset (isClosed_tsupport f) (closure_minimal hsupp hK.isClosed)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro v
    by_cases hv : v ∈ K
    · have hvS := hKS hv
      have heq : f =ᶠ[𝓝 v] (fun u => J u • g (e u)) :=
        Filter.eventually_of_mem (e.open_source.mem_nhds hvS)
          (fun u hu => indicator_of_mem hu _)
      exact ((hJ v hvS).continuousAt (e.open_source.mem_nhds hvS)).smul
        (hg.continuousAt.comp ((e.continuousOn v hvS).continuousAt
          (e.open_source.mem_nhds hvS))) |>.congr_of_eventuallyEq heq
    · have heq : f =ᶠ[𝓝 v] (fun _ => 0) :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hv)
          (fun u hu => by
            by_contra h
            exact hu (hsupp h))
      exact continuousAt_const.congr_of_eventuallyEq heq
  exact ⟨hf, hfc, hf.integrable_of_hasCompactSupport hfc⟩

end GaussianFourier
