import Exterior

/-!
# Reducción del caso positivo de tres sumandos a la cobertura por perfiles
-/
noncomputable section
open Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

variable {D : ℕ} {x y : List Nat} {s : Diario} {a b : Forma3}

theorem anexar_uno (h : Ternaria x) : Ternaria (x++[1]) := by
  intro i e
  rcases List.mem_append.mp e with t|t
  · exact h _ t
  rw [List.mem_singleton.mp t]
  decide

theorem antes_uno (h : Ternaria x) : Ternaria (1::x) := List.forall_mem_cons.mpr ⟨by decide,h⟩

theorem rango_exterior (h : Ternaria x) (k : Ternaria y) :
    Reflejo.Rango (guionExt x y) := by
  intro a u
  rcases List.mem_append.mp u with v|v
  · exact sector_apto _ _ (antes_uno h) (antes_uno k) _ v
  rcases List.mem_append.mp v with v|v
  · exact sector_apto _ _ (antes_uno k) (anexar_uno h) _ v
  exact sector_apto _ _ (anexar_uno h) (anexar_uno k) _ v

theorem exterior (d : 3≤D) (e : (guia3 a).length=(guia3 b).length) :
    ∃ s, Material D (some a) (some b) s := by
  obtain ⟨u,v,w⟩ := sectores e
  have z := inicio_tres u v w
  have h := cambios_ext e
  refine ⟨_,z,h,rango_exterior (cifras _) (cifras _),?_,?_⟩
  · have r := recuento h z
    rw [u.largo e (by decide),v.largo e (by decide),w.largo e (by decide),
      largo_exterior e,vivos,← z.1,← z.1,← z.1] at r
    simp only [Prefijos.inicial,Bool.toNat_true] at r
    omega
  exact de_tres_pares (medidas_exteriores u e (by decide))
    (medidas_exteriores v e (by decide)) (medidas_exteriores w e (by decide))

def sinMarcas : Diario := [(0,1),(1,1),(2,1)]
def marcaSola : Diario := [(0,1),(1,1),(2,1),(1,1),(0,1)]

theorem inicio_breve (s : Diario) (h : ∃ l, s=(0,1)::(1,1)::(2,1)::l) :
    Concuerda Prefijos.inicial s := by
  obtain ⟨l,rfl⟩ := h
  constructor
  · intro i
    rcases tres i with rfl|rfl|rfl <;> rfl
  intro i j ne _ _
  rcases tres i with rfl|rfl|rfl <;> rcases tres j with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | rfl

theorem vacio (d : 3≤D) : Material D none none sinMarcas := by
  refine ⟨inicio_breve _ ⟨[],rfl⟩,?_,?_,le_trans (b:=3) ?_ d,?_⟩
  · unfold sinMarcas
    simp [cambios]
  · simp [Reflejo.Rango,sinMarcas]
  · change 0 ≤ 3
    decide
  intro i j n
  rcases tres i with rfl|rfl|rfl <;> rcases tres j with rfl|rfl|rfl <;>
    first | exact (n rfl).elim | rfl

theorem una_marca (d : 3≤D) (f : guia3 a=[]) : Material D (some a) none marcaSola := by
  refine ⟨inicio_breve _ ⟨[(1,1),(0,1)],rfl⟩,?_,?_,le_trans (b:=3) ?_ d,?_⟩
  · simp [cambios,marcaSola]
  · simp [Reflejo.Rango,marcaSola]
  · change 1 ≤ 3
    decide
  intro i j n
  rcases tres i with rfl|rfl|rfl <;> rcases tres j with rfl|rfl|rfl <;>
    first | exact (n rfl).elim | rfl | exact ⟨1,by rw [f];rfl⟩

theorem Cobertura.material (h : Cobertura D) (d : 3≤D) (x y : Forma)
    (z : cantidad (hojas x) (hojas y)) : ∃ s, Material D x y s := by
  have zero : hojas none=0 := rfl
  unfold cantidad at z
  cases x with
  | none =>
    cases y with
    | none => exact ⟨_,vacio d⟩
    | some b => rw [zero,← largo3] at z;omega
  | some a =>
    cases y with
    | none =>
      rw [zero,← largo3] at z
      exact ⟨_,una_marca d (List.length_eq_zero_iff.mp (by omega))⟩
    | some b =>
      rw [← largo3,← largo3] at z
      rcases z with t|t
      · exact exterior d (by omega)
      exact interior h (by omega)

theorem Cobertura.formas (h : Cobertura D) (d : 3≤D) :
    CubreFormas (reloj D) (ancho (reloj D)) := suficiente (h.material d)

theorem Cobertura.tres_operaciones (h : Cobertura D) (d : 3≤D)
    {a b c : Ord} (x : Modelos.Operacion a) (y : Modelos.Operacion b) (z : Modelos.Operacion c)
    (num : (a+b+c).card ≤ ℵ₀) : Modelos.Particion (ω^(ω^(a+b+c))) :=
  (h.formas d).particion x y z num

end Particion592.Interaccion.Arboles
#print Particion592.Interaccion.Arboles.Cobertura
#check Particion592.Interaccion.Arboles.Cobertura.tres_operaciones
#print axioms Particion592.Interaccion.Arboles.Cobertura.tres_operaciones
