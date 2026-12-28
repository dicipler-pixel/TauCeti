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
#check @TauCeti.mdifferentiableAt_range_section_iff
#check @TauCeti.rangeInnerProductSpace_inner
#check @TauCeti.rangeConnection
#check @TauCeti.contMDiffCovariantDerivative_rangeConnection
#check @TauCeti.isMetricCompatible_rangeConnection
#check @NormedSpace.normalize_smul_of_tower
#check @CovariantDerivative.IsHermitianLine.apply_eq_phaseForm_smul
#check @TauCeti.pauliProjection_neg
#check @TauCeti.pauliProjection_apply_neg_apply
#check @TauCeti.pauliComplexStructure_apply
#check @TauCeti.contMDiff_pauliComplexStructure
#check @TauCeti.coe_pauliSection
#check @TauCeti.pauliCLM_apply
#check @TauCeti.contMDiffAt_pauliTransition
#check @CovariantDerivative.IsHermitianLine.phaseForm_sub_eq_logDeriv
#check @TauCeti.pauliCLM_commutator_apply
#check @TauCeti.coe_pauliSection_hopfMap
#check @TauCeti.coe_pauliSection_hopfMap_hopfSection
#check @TauCeti.pauliTransition_hopfMap_hopfSection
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

#print axioms TauCeti.rangeInnerProductSpace_inner
#print axioms TauCeti.mdifferentiableAt_range_section_iff
#print axioms CovariantDerivative.IsHermitianLine.phaseForm_sub_eq_logDeriv
#print axioms TauCeti.pauliCLM_commutator_apply
#print axioms TauCeti.dotProduct_mvfderiv_eq_zero

open Bundle Metric TauCeti TauCeti.ComplexProjectiveSpace
open scoped ComplexConjugate ContDiff EuclideanSpace InnerProductSpace Manifold Topology
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : ℝ³) 1

-- Recover the previous ambient-section gauge statement from the generic iff and gauge law.
example {ε : ℤˣ} {x : S²} {s s' : Π y, PauliLine ε y} {g : S² → ℂ}
    (hs : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ²) (fun y ↦ (s y : ℂ²)) x)
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x)
    (hev : (fun y ↦ (s' y : ℂ²)) =ᶠ[𝓝 x] g • fun y ↦ (s y : ℂ²))
    (hg₁ : ‖g x‖ = 1) (hs₁ : ‖s x‖ = 1) (v : TangentSpace (𝓡 2) x) :
    pauliPhaseForm ε s' x v - pauliPhaseForm ε s x v =
      ((g x)⁻¹ * mvfderiv (𝓡 2) g x v).im := by
  have hb := (mdifferentiableAt_range_section_iff (contMDiff_pauliProjection ε)
    (isIdempotentElem_pauliProjection ε) (nonempty_pauliLineEquiv ε) (by simp)
    (s := s) (x := x)).2 hs
  exact (isHermitianLine_pauliConnection ε).phaseForm_sub_eq_logDeriv
    (pauliComplexStructure_apply ε) hb hg (hev.mono fun y hy ↦ Subtype.ext hy) hg₁ hs₁ v

-- Original positive band and additional negative band; no sign rewritten silently.
example (k : Fin 2) (b : ComplexProjectiveSpace 1) :
    (pauliSection 1 k (hopfMap (hopfSection k b)) : ℂ²) = (hopfSection k b).val :=
  coe_pauliSection_hopfMap_hopfSection k b (one_smul ℤˣ (hopfMap (hopfSection k b))).symm

example (k : Fin 2) (b : ComplexProjectiveSpace 1) (x : S²)
    (hx : hopfMap (hopfSection k b) = (-1 : ℤˣ) • x) :
    (pauliSection (-1) k x : ℂ²) = (hopfSection k b).val :=
  coe_pauliSection_hopfMap_hopfSection k b hx

example {b : ComplexProjectiveSpace 1} (hb₀ : b ∈ affineOpen 0) (hb₁ : b ∈ affineOpen 1) :
    pauliTransition 1 (hopfMap (hopfSection 0 b)) = (hopfTransition 0 1 b : ℂ) :=
  pauliTransition_hopfMap_hopfSection hb₀ hb₁ (one_smul ℤˣ (hopfMap (hopfSection 0 b))).symm

example {b : ComplexProjectiveSpace 1} (hb₀ : b ∈ affineOpen 0) (hb₁ : b ∈ affineOpen 1)
    (x : S²) (hx : hopfMap (hopfSection 0 b) = (-1 : ℤˣ) • x) :
    pauliTransition (-1) x = (hopfTransition 0 1 b : ℂ) :=
  pauliTransition_hopfMap_hopfSection hb₀ hb₁ hx

-- No finite-dimensional or complete ground-field assumption: arbitrary Banach ambient model.
section V15GeneralRange

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] [CompleteSpace F]
  {n : ℕ∞ω} {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜 𝕜' F']

example
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff I (I.prod 𝓘(𝕜, F' →L[𝕜] F)) n fun x ↦ TotalSpace.mk' (F' →L[𝕜] F)
      (E := fun x ↦ (p x).range →L[𝕜] Bundle.Trivial B F x) x (rangeInclusion 𝕜 p x) :=
  contMDiff_rangeInclusion hp hidem hF'

example
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] F')) n fun x ↦ TotalSpace.mk' (F →L[𝕜] F')
      (E := fun x ↦ Bundle.Trivial B F x →L[𝕜] (p x).range) x (rangeRetraction 𝕜 p x) :=
  contMDiff_rangeRetraction hp hidem hF'

example [IsManifold I 1 B]
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) (n + 1) p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    CovariantDerivative.ContMDiffCovariantDerivative
      (rangeConnection hp hidem hF' (by simp)) n :=
  contMDiffCovariantDerivative_rangeConnection hp hidem hF'

end V15GeneralRange

-- Arbitrary complete real Hilbert ambient model, no finite-dimensional range assumption.
section V15GeneralMetric

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace 𝕜' F]
  [IsScalarTower ℝ 𝕜' F] [CompleteSpace F] {n : ℕ∞ω} {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜' F']
  [IsScalarTower ℝ 𝕜' F']

example
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    let _ := rangeInnerProductSpace p
    IsContMDiffRiemannianBundle I n F' (fun x ↦ (p x).range) :=
  isContMDiffRiemannianBundle_range hp hidem hF'

end V15GeneralMetric

example (w : ℂ) (p : ℂ²) :
    NormedSpace.normalize (w • p) = NormedSpace.normalize w • NormedSpace.normalize p :=
  NormedSpace.normalize_smul_of_tower w p

#print axioms NormedSpace.normalize_smul_of_tower
#print axioms TauCeti.isContMDiffRiemannianBundle_range
#print axioms TauCeti.contMDiff_rangeInclusion
#print axioms TauCeti.contMDiff_rangeRetraction
