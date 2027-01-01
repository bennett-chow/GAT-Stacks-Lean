import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Finite assembly on the original supplied graph maps.
Only input localization is used. Output limits are forced by the actual
continuous H1-to-L2 operator and the faithful target inclusion. -/
noncomputable section
namespace Smoothability.DiracLocalGraph
open Filter Set
open scoped Topology

variable {𝕜 S A B LA LB J : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup S] [Module 𝕜 S]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup LA] [NormedSpace 𝕜 LA]
  [NormedAddCommGroup LB] [NormedSpace 𝕜 LB]
  [Fintype J]

/-- Identify both sums of local graph limits using only the input partition
identity. The output identity follows from the actual smooth operator square. -/
theorem finite_graph_limits_eq
    (e : S →ₗ[𝕜] A) (d : S →ₗ[𝕜] B)
    (iA : A →L[𝕜] LA) (hiA : Function.Injective iA)
    (iB : B →L[𝕜] LB) (hiB : Function.Injective iB)
    (D : A →L[𝕜] LB) (hD : ∀ ψ, D (e ψ) = iB (d ψ))
    (P : J → LA →L[𝕜] LA)
    (ψ : J → ℕ → S) (v : J → A) (w : J → B) (u : A) (f : B)
    (hv : ∀ j, Tendsto (fun n => e (ψ j n)) atTop (𝓝 (v j)))
    (hw : ∀ j, Tendsto (fun n => d (ψ j n)) atTop (𝓝 (w j)))
    (hinput : ∀ j, iA (v j) = P j (iA u))
    (hpartition : ∑ j, P j (iA u) = iA u)
    (huf : D u = iB f) :
    (∑ j, v j) = u ∧ (∑ j, w j) = f := by
  classical
  have hsumv : (∑ j, v j) = u := by
    apply hiA
    calc
      iA (∑ j, v j) = ∑ j, iA (v j) := by simp only [map_sum]
      _ = ∑ j, P j (iA u) := Finset.sum_congr rfl (fun j _ => hinput j)
      _ = iA u := hpartition
  have hgraph (j : J) : D (v j) = iB (w j) := by
    have hleft : Tendsto (fun n => D (e (ψ j n))) atTop (𝓝 (D (v j))) :=
      (D.continuous.tendsto (v j)).comp (hv j)
    have hright : Tendsto (fun n => D (e (ψ j n))) atTop (𝓝 (iB (w j))) := by
      simpa only [Function.comp_def, hD] using
        (iB.continuous.tendsto (w j)).comp (hw j)
    exact tendsto_nhds_unique hleft hright
  refine ⟨hsumv, hiB ?_⟩
  calc
    iB (∑ j, w j) = ∑ j, iB (w j) := by simp only [map_sum]
    _ = ∑ j, D (v j) := Finset.sum_congr rfl (fun j _ => (hgraph j).symm)
    _ = D (∑ j, v j) := by simp only [map_sum]
    _ = D u := congrArg D hsumv
    _ = iB f := huf

/-- The pointwise finite sum of the original local smooth sections is one
sequence approximating u and its actual smooth Dirac image in H1. -/
theorem finite_graph_sequence_tendsto
    (e : S →ₗ[𝕜] A) (d : S →ₗ[𝕜] B)
    (iA : A →L[𝕜] LA) (hiA : Function.Injective iA)
    (iB : B →L[𝕜] LB) (hiB : Function.Injective iB)
    (D : A →L[𝕜] LB) (hD : ∀ ψ, D (e ψ) = iB (d ψ))
    (P : J → LA →L[𝕜] LA)
    (ψ : J → ℕ → S) (v : J → A) (w : J → B) (u : A) (f : B)
    (hv : ∀ j, Tendsto (fun n => e (ψ j n)) atTop (𝓝 (v j)))
    (hw : ∀ j, Tendsto (fun n => d (ψ j n)) atTop (𝓝 (w j)))
    (hinput : ∀ j, iA (v j) = P j (iA u))
    (hpartition : ∑ j, P j (iA u) = iA u)
    (huf : D u = iB f) :
    Tendsto (fun n => e (∑ j, ψ j n)) atTop (𝓝 u) ∧
      Tendsto (fun n => d (∑ j, ψ j n)) atTop (𝓝 f) := by
  classical
  obtain ⟨hsumv, hsumw⟩ := finite_graph_limits_eq
    e d iA hiA iB hiB D hD P ψ v w u f hv hw hinput hpartition huf
  constructor
  · simpa only [map_sum, hsumv] using
      tendsto_finsetSum Finset.univ (fun j _ => hv j)
  · simpa only [map_sum, hsumw] using
      tendsto_finsetSum Finset.univ (fun j _ => hw j)

end Smoothability.DiracLocalGraph
