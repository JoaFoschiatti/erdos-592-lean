import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Principal

/-!
# El criterio con la forma normal de Cantor de Mathlib

Se cuentan los coeficientes con multiplicidad. Esta parte solo usa
aritmética ordinal y se puede comprobar sin construir los certificados.
-/
noncomputable section
open Ordinal
open scoped Ordinal
namespace Erdos592.Canon
universe u

/-- El coeficiente de un término de la forma normal en base ω es finito. -/
def coef (c : Ordinal.{u}) : ℕ :=
  if h : c < ω then (Ordinal.lt_omega0.mp h).choose else 0

theorem coef_nat (n : ℕ) : coef (n : Ordinal.{u}) = n := by
  rw [coef, dite_eq_left (natCast_lt_omega0 n)]
  exact Nat.cast_injective (R := Ordinal.{u})
    (Ordinal.lt_omega0.mp (natCast_lt_omega0 n)).choose_spec.symm

theorem coef_correcto {γ : Ordinal.{u}} {p : Ordinal.{u} × Ordinal.{u}}
    (hp : p ∈ Ordinal.CNF ω γ) : (coef p.2 : Ordinal.{u}) = p.2 := by
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (Ordinal.CNF.snd_lt one_lt_omega0 hp)
  rw [hn,coef_nat]

/-- Lista de los exponentes, repitiendo cada uno según su coeficiente. -/
def exponentes (γ : Ordinal.{u}) : List Ordinal.{u} :=
  (Ordinal.CNF ω γ).flatMap (fun p => List.replicate (coef p.2) p.1)

theorem vacia : exponentes (0 : Ordinal.{u}) = [] := by
  simp [exponentes]

theorem bloque {ξ r : Ordinal.{u}} (hr : r < ω^ξ) (n : ℕ) :
    exponentes (ω^ξ * (n : Ordinal) + r) =
      List.replicate n ξ ++ exponentes r := by
  cases n with
  | zero => simp
  | succ n =>
    have h : ((n+1 : ℕ) : Ordinal.{u}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    unfold exponentes
    rw [Ordinal.CNF.opow_mul_add one_lt_omega0 h (natCast_lt_omega0 _) hr,
      List.flatMap_cons,coef_nat]

theorem prefijar {ξ r : Ordinal.{u}} (hr : r < ω^(Order.succ ξ)) :
    exponentes (ω^ξ+r) = ξ :: exponentes r := by
  rw [show Order.succ ξ = ξ+1 from rfl,opow_add_one] at hr
  obtain ⟨q,hq,s,hs,rfl⟩ := Ordinal.lt_mul_iff.mp hr
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hq
  have eq : ω^ξ + ω^ξ*(n : Ordinal) = ω^ξ*((n+1 : ℕ) : Ordinal) := by
    rw [Nat.cast_succ,Nat.cast_add_one_comm,mul_add,mul_one]
  rw [← add_assoc,eq,bloque hs,bloque hs,List.replicate_succ,List.cons_append]

theorem cabeza {γ : Ordinal.{u}} (e : γ ≠ 0) :
    exponentes γ = log ω γ :: exponentes (γ-ω^log ω γ) := by
  have a := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω e)
  have b := (Ordinal.sub_le_self γ (ω^log ω γ)).trans_lt
    (lt_opow_succ_log_self one_lt_omega0 γ)
  exact (congrArg exponentes a.symm).trans (prefijar b)

theorem es_cero {γ : Ordinal.{u}} (h : exponentes γ = []) : γ=0 := by
  by_contra e
  rw [cabeza e] at h
  contradiction

theorem separar {γ ξ : Ordinal.{u}} {l : List Ordinal.{u}}
    (h : exponentes γ = ξ :: l) :
    ∃ r, γ = ω^ξ+r ∧ exponentes r = l ∧ ξ=log ω γ ∧ r ≤ γ := by
  have ne : γ≠0 := by rintro rfl; rw [vacia] at h; contradiction
  rw [cabeza ne] at h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  exact ⟨_,(Ordinal.add_sub_cancel_of_le (opow_log_le_self ω ne)).symm,rfl,rfl,
    Ordinal.sub_le_self _ _⟩

theorem uno (x : Ordinal.{u}) : exponentes (ω^x) = [x] := by
  have r := prefijar (ξ:=x) (r:=0) (opow_pos _ omega0_pos)
  rwa [add_zero,vacia] at r

theorem menor {x y : Ordinal.{u}} (p : y≤x) : ω^y < ω^(Order.succ x) :=
  (opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ_iff.mpr p)

theorem dos {x y : Ordinal.{u}} (p : y≤x) : exponentes (ω^x+ω^y) = [x,y] := by
  rw [prefijar (menor p),uno]

theorem tres {x y z : Ordinal.{u}} (p : y≤x) (q : z≤y) :
    exponentes (ω^x+ω^y+ω^z) = [x,y,z] := by
  have a := isPrincipal_add_omega0_opow _ (menor p) (menor (q.trans p))
  rw [add_assoc,prefijar a,dos q]

def prueba (γ : Ordinal.{u}) : Prop :=
  let xs := exponentes γ
  xs.length ≤ 2 ∨ (xs.length = 3 ∧ ∀ x ∈ xs, x=0 ∨ ω^x=x)

theorem lectura (γ : Ordinal.{u}) : prueba γ ↔
    (γ=0 ∨
    (∃ ξ : Ordinal.{u}, γ=ω^ξ) ∨
    (∃ ξ η : Ordinal.{u}, η ≤ ξ ∧ γ=ω^ξ+ω^η) ∨
    (∃ ξ η ζ : Ordinal.{u}, η ≤ ξ ∧ ζ ≤ η ∧ γ=ω^ξ+ω^η+ω^ζ ∧
      (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ))) := by
  unfold prueba
  constructor
  · intro h
    cases e : exponentes γ with
    | nil => exact .inl (es_cero e)
    | cons x l =>
      obtain ⟨a,ea,ha,ex,la⟩ := separar e
      right
      cases l with
      | nil => exact .inl ⟨x,by rw [ea,es_cero ha,add_zero]⟩
      | cons y m =>
        obtain ⟨b,eb,hb,ey,lb⟩ := separar ha
        have p : y ≤ x := by rw [ey,ex]; exact log_mono_right _ la
        right
        cases m with
        | nil => exact .inl ⟨x,y,p,by rw [ea,eb,es_cero hb,add_zero]⟩
        | cons z l =>
          have t : (x::y::z::l).length ≤ 2 ∨
              ((x::y::z::l).length = 3 ∧ ∀ w ∈ x::y::z::l, w=0 ∨ ω^w=w) := by
            simpa only [e] using h
          have empty : l = [] := by
            apply List.length_eq_zero_iff.mp
            simp only [List.length_cons] at t
            omega
          subst l
          have ht := (t.resolve_left (by change ¬(3:ℕ) ≤ 2; decide)).2
          obtain ⟨c,ec,hc,ez,_⟩ := separar hb
          have q : z ≤ y := by rw [ez,ey]; exact log_mono_right _ lb
          exact .inr ⟨x,y,z,p,q,by rw [ea,eb,ec,es_cero hc,add_zero,add_assoc],
            ht x (by simp),ht y (by simp),ht z (by simp)⟩
  rintro (rfl|⟨x,rfl⟩|⟨x,y,p,rfl⟩|⟨x,y,z,p,q,rfl,hx,hy,hz⟩)
  · simp [vacia]
  · simp [uno]
  · simp [dos p]
  · right
    rw [tres p q]
    refine ⟨rfl,?_⟩
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

/-- Los sumandos de la expansión de Cantor, conservando las repeticiones. -/
def sumandos (γ : Ordinal.{u}) := (exponentes γ).map (fun x => ω^x)

def admite (γ : Ordinal.{u}) : Prop :=
  (sumandos γ).length ≤ 2 ∨
    ((sumandos γ).length = 3 ∧ ∀ s ∈ sumandos γ, s=1 ∨ ω^s=s)

theorem prueba_iff (γ : Ordinal.{u}) : admite γ ↔ prueba γ := by
  unfold admite sumandos prueba
  simp only [List.length_map,List.forall_mem_map]
  have estricta : StrictMono (fun x : Ordinal.{u} => ω^x) :=
    fun _ _ h => (opow_lt_opow_iff_right one_lt_omega0).mpr h
  have u (x : Ordinal.{u}) : ω^x=1 ↔ x=0 :=
    ⟨fun h => estricta.injective (h.trans (opow_zero _).symm),fun h => h ▸ opow_zero _⟩
  have e (x : Ordinal.{u}) : ω^(ω^x)=ω^x ↔ ω^x=x :=
    ⟨fun h => estricta.injective h, fun h => congrArg (fun y : Ordinal.{u} => ω^y) h⟩
  simp only [u,e]

/-- β = 1 se obtiene con log ω β = 0. La lista de sumandos de 0 es vacía. -/
def criterio (β : Ordinal.{u}) : Prop :=
  β=0 ∨ β=2 ∨ (β = ω^(log ω β) ∧ admite (log ω β))

theorem respuesta (β : Ordinal.{u}) : criterio β ↔
    β=0 ∨ β=2 ∨ ∃ γ : Ordinal.{u}, β=ω^γ ∧
    (γ=0 ∨
    (∃ ξ : Ordinal.{u}, γ=ω^ξ) ∨
    (∃ ξ η : Ordinal.{u}, η ≤ ξ ∧ γ=ω^ξ+ω^η) ∨
    (∃ ξ η ζ : Ordinal.{u}, η ≤ ξ ∧ ζ ≤ η ∧ γ=ω^ξ+ω^η+ω^ζ ∧
      (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ))) := by
  unfold criterio
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨e,h⟩
    exact ⟨_,e,(lectura _).mp ((prueba_iff _).mp h)⟩
  · rintro ⟨γ,rfl,h⟩
    rw [log_opow one_lt_omega0]
    exact ⟨rfl,(prueba_iff _).mpr ((lectura _).mpr h)⟩

/-- Tres copias de una misma potencia. La condición se aplica al valor
de cada copia y no al coeficiente comprimido. -/
theorem repetido (x : Ordinal.{u}) :
    criterio (ω^(ω^x * 3)) ↔ ω^x=1 ∨ ω^(ω^x)=ω^x := by
  have t : ω^x * 3 = ω^x+ω^x+ω^x := by
    have tres_nat : (3 : Ordinal.{u}) = 1+1+1 := by
      exact_mod_cast (show (3:ℕ)=1+1+1 by rfl)
    rw [tres_nat,mul_add,mul_add,mul_one]
  have h : 0 < ω^x+ω^x+ω^x :=
    lt_of_lt_of_le (opow_pos x omega0_pos) le_add_self
  have p : (2:Ordinal.{u}) < ω^(ω^x+ω^x+ω^x) := by
    have two : (2:Ordinal.{u}) < ω := by simpa using natCast_lt_omega0 (2:ℕ)
    have le : (1:Ordinal.{u}) ≤ ω^x+ω^x+ω^x := Order.one_le_iff_ne_zero.mpr h.ne'
    exact two.trans_le ((opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos le))
  have q : (0:Ordinal.{u}) < ω^(ω^x+ω^x+ω^x) := opow_pos _ omega0_pos
  rw [t,criterio,log_opow one_lt_omega0]
  simp [p.ne',q.ne',admite,sumandos,tres (x:=x) le_rfl le_rfl]


end Erdos592.Canon
#print Erdos592.Canon.coef
#print Erdos592.Canon.exponentes
#print Erdos592.Canon.sumandos
#print Erdos592.Canon.admite
#print Erdos592.Canon.criterio
#check Erdos592.Canon.repetido
#print axioms Erdos592.Canon.repetido
#check Erdos592.Canon.respuesta
#print axioms Erdos592.Canon.respuesta
