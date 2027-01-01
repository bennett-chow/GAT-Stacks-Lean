import IndexTheory.Tensor.AlternatingKernel
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! # A four-form evaluated relative to a transverse direction -/
noncomputable section
open Module
namespace ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If two arguments lie in a hyperplane, a top four-form depends only on
the transverse parts of the other two arguments. -/
theorem apply_four_eq_transverse (hdim : finrank ℝ E = 4)
    (A : E [⋀^Fin 4]→L[ℝ] ℝ) (f : E →ₗ[ℝ] ℝ)
    (u a b X Y : E) (hu : f u = 1) (ha : f a = 0) (hb : f b = 0) :
    A ![X,Y,a,b] = f X * A ![u,Y,a,b] + f Y * A ![X,u,a,b] := by
  have hf : f ≠ 0 := by intro h; norm_num [h] at hu
  have hz : A ![X - f X • u,Y - f Y • u,a,b] = 0 :=
    apply_eq_zero_of_common_kernel hdim A _ f hf (by
      intro i
      fin_cases i
      · simp [hu]
      · simp [hu]
      · exact ha
      · exact hb)
  have hsub₀ (x y z : E) : A ![x-y,z,a,b] = A ![x,z,a,b] - A ![y,z,a,b] :=
    congrArg (fun B : E [⋀^Fin 3]→L[ℝ] ℝ => B ![z,a,b]) (map_sub A.curryLeft x y)
  have hsub₁ (x y z : E) : A ![x,y-z,a,b] = A ![x,y,a,b] - A ![x,z,a,b] :=
    congrArg (fun B : E [⋀^Fin 2]→L[ℝ] ℝ => B ![a,b]) (map_sub (A.curryLeft x).curryLeft y z)
  have hsmul₀ (c : ℝ) (x y : E) : A ![c • x,y,a,b] = c * A ![x,y,a,b] :=
    congrArg (fun B : E [⋀^Fin 3]→L[ℝ] ℝ => B ![y,a,b]) (map_smul A.curryLeft c x)
  have hsmul₁ (c : ℝ) (x y : E) : A ![x,c • y,a,b] = c * A ![x,y,a,b] :=
    congrArg (fun B : E [⋀^Fin 2]→L[ℝ] ℝ => B ![a,b]) (map_smul (A.curryLeft x).curryLeft c y)
  have huu : A ![u,u,a,b] = 0 := A.map_eq_zero_of_eq _ (by rfl : (![u,u,a,b] : Fin 4 → E) 0 = ![u,u,a,b] 1) (by decide : (0 : Fin 4) ≠ 1)
  rw [hsub₀,hsub₁,hsmul₀,hsub₁,hsmul₁,hsmul₁,huu] at hz
  linarith

end ContinuousAlternatingMap
