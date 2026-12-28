import TauCeti.Geometry.Manifold.Instances.Sphere.PauliLine.HopfForm
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.IdempotentRange

-- API/placement smoke tests: check actual exported signatures.
#check @TauCeti.rangeInclusion
#check @TauCeti.rangeRetraction
#check @TauCeti.rangeRetraction_rangeInclusion
#check @TauCeti.contMDiff_rangeInclusion
#check @TauCeti.contMDiff_rangeRetraction
#check @TauCeti.mdifferentiableAt_coe_range
#check @TauCeti.rangeConnection
#check @TauCeti.contMDiffCovariantDerivative_rangeConnection
#check @TauCeti.isMetricCompatible_rangeConnection
#check @NormedSpace.inv_norm_smul_eq_normalize_smul
#check @CovariantDerivative.IsHermitianLine.apply_eq_phaseForm_smul
#check @TauCeti.pauliProjection_neg
#check @TauCeti.pauliProjection_apply_neg_apply
#check @TauCeti.pauliComplexStructure_apply
#check @TauCeti.contMDiff_pauliComplexStructure
#check @TauCeti.coe_pauliSection
#check @TauCeti.pauliCLM_apply
#check @TauCeti.contMDiffAt_pauliTransition
#check @TauCeti.pauliPhaseForm_sub_eq_logDeriv
#check @Submodule.coe_inner
#check @TauCeti.instTopologicalSpaceTotalSpaceRange
#check @TauCeti.pauliLineEquiv
#check @TauCeti.coe_pauliLineEquiv_apply
#check @TauCeti.pauliLineEquiv_symm_apply
#synth TopologicalSpace (Bundle.TotalSpace ℂ (TauCeti.PauliLine 1))
#check @TauCeti.dotProduct_mvfderiv_eq_zero
#check @TauCeti.normSq_add_normSq_sphere
#check @TauCeti.pauliTransition_apply
#check @TauCeti.pauliConnection_pauliSection
#check @TauCeti.pauliPhaseForm_pauliSection_zero
#check @TauCeti.pauliPhaseForm_pauliSection_one
#check @TauCeti.pauliPhaseForm_pauliSection_one_sub_zero

#print axioms TauCeti.curvatureTensor_pauliConnection
#print axioms TauCeti.isHermitianLine_pauliConnection
#print axioms TauCeti.integralTopForm_pauliCurvatureForm
#print axioms TauCeti.inv_two_pi_mul_integralTopForm_pauliCurvatureForm
#print axioms TauCeti.inv_two_pi_mul_integralTopForm_pauliCurvatureForm_one_add_neg_one
#print axioms TauCeti.mpullback_hopfMap_pauliCurvatureForm
#print axioms TauCeti.I_mul_trace_pauli_commutator_hopfMap
#print axioms TauCeti.coe_pauliSection_hopfMap_hopfSection
#print axioms TauCeti.pauliTransition_hopfMap_hopfSection
#print axioms TauCeti.pauliPhaseForm_eq_mpullback_sphereContactForm
#print axioms TauCeti.rangeConnection
#print axioms TauCeti.contMDiffCovariantDerivative_rangeConnection
#print axioms TauCeti.isMetricCompatible_rangeConnection

-- Cross-module regression 1: polarization avoids any definitional equality requirement
-- between the local range inner product and the restricted submodule's inner product.
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (p : Unit → F →L[ℂ] F) (a c : (p ()).range) :
    let _ := TauCeti.rangeInnerProductSpace p ()
    inner ℝ a c = inner ℝ (a : F) (c : F) := by
  let _ := TauCeti.rangeInnerProductSpace p ()
  dsimp only
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two a c,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two (a : F) (c : F)]
  simp only [← Submodule.norm_coe a, ← Submodule.norm_coe c, ← Submodule.norm_coe (a - c),
    Submodule.coe_sub]

-- Cross-module regression 2: the retraction characteristic is a separate rewrite.
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (p : Unit → F →L[ℂ] F) (a : (p ()).range) (b : F) :
    let _ := TauCeti.rangeInnerProductSpace p ()
    inner ℝ a (TauCeti.rangeRetraction ℝ p () b) = inner ℝ (a : F) (p () b) := by
  let _ := TauCeti.rangeInnerProductSpace p ()
  dsimp only
  have hinner (c : (p ()).range) : inner ℝ a c = inner ℝ (a : F) (c : F) := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two a c,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two (a : F) (c : F)]
    simp only [← Submodule.norm_coe a, ← Submodule.norm_coe c, ← Submodule.norm_coe (a - c),
      Submodule.coe_sub]
  rw [hinner, TauCeti.coe_rangeRetraction_apply]

-- Concrete Pauli fibre regression 1: the forward/backward bundled maps are inverse.
example {ε : ℤˣ} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hz : TauCeti.hopfMap z = ε • x) (zL : TauCeti.PauliLine ε x)
    (hzL : (zL : EuclideanSpace ℂ (Fin 2)) = (z : EuclideanSpace ℂ (Fin 2)))
    (w : TauCeti.PauliLine ε x) :
    ContinuousLinearMap.toSpanSingleton ℂ zL (innerSL ℂ zL w) = w := by
  rw [ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply]
  apply Subtype.ext
  rw [Submodule.coe_smul, Submodule.coe_inner, hzL]
  exact (TauCeti.pauliProjection_eq_inner_smul hz (w : EuclideanSpace ℂ (Fin 2))).symm.trans
    (TauCeti.pauliProjection_coe w)

-- Concrete Pauli fibre regression 2: the second inverse through ambient complex inner.
example {ε : ℤˣ} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (zL : TauCeti.PauliLine ε x) (c : ℂ)
    (hzz : inner ℂ (zL : EuclideanSpace ℂ (Fin 2)) (zL : EuclideanSpace ℂ (Fin 2)) = 1) :
    innerSL ℂ zL (ContinuousLinearMap.toSpanSingleton ℂ zL c) = c := by
  rw [ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, Submodule.coe_inner,
    Submodule.coe_smul, inner_smul_right, hzz, mul_one]

-- Concrete Pauli real-fibre regression: use the exact chosen metric instance explicitly.
example {ε : ℤˣ} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (a b : TauCeti.PauliLine ε x) :
    let _ := TauCeti.rangeInnerProductSpace (TauCeti.pauliProjection ε) x
    inner ℝ (Complex.I • a) b = -inner ℝ a (Complex.I • b) := by
  let _ := TauCeti.rangeInnerProductSpace (TauCeti.pauliProjection ε) x
  dsimp only
  have hI (v w : TauCeti.PauliLine ε x) :
      inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w :=
    TauCeti.real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) (E := TauCeti.PauliLine ε x)
      Complex.norm_I v w
  exact @TauCeti.real_inner_I_smul_left (TauCeti.PauliLine ε x) _
    (TauCeti.rangeInnerProductSpace (TauCeti.pauliProjection ε) x) _ hI a b
