import VentanaK
import Restar

/-!
# Agotamiento de las palabras impares

Una excepción tendría que pertenecer al residuo de todas las restas.
También lo tendría que hacer su reflejo. Una última terna expresa que
el residuo es disjunto de su propio reflejado.
-/
namespace Particion592.Nucleo
open Verificador (Cubre Exhaustivo)

def alterna (V : Ventana) (q : Nat) :=
  V.incluye q && !(q.testBit 0) && tresVeces (fun k => V.salto q k==negado q)

def resto (p : Terna) (i : Nat) := negado (campo p.a i)

def queda (p : Terna) (n : Nat) :=
  (List.range n).all fun i => campo p.c i==resto p (i+1)

def ultimo (p : Terna) (E : Espejos) (n : Nat) :=
  0<E.cant && campo E.der 0==resto p n &&
    campo E.izq 0==negado (campo p.b n) && campo p.c n==campo p.b n

variable {A : Mundo} {V : Ventana} {E : Espejos} {p : Terna}
    {n l i q : Nat} {w : List Nat}

theorem acepta_impares (g : Fidedigna V A) (h : alterna V q) (v : ternaria w) :
    A.acepta q w=decide (w.length%2=1) := by
  obtain ⟨b,k⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨r,u⟩ := Bool.and_eq_true_iff.mp b
  induction w with
  | nil =>
    rw [Mundo.acepta]
    simpa using u
  | cons x w ih =>
    obtain ⟨a,c⟩ := romper v
    rw [Mundo.acepta,← g _ r x a.1 a.2,eq_of_beq (para_tres k a.1 a.2),
      complementario,ih c,List.length_cons]
    by_cases z : w.length%2=1
    · simp [z,show ¬(w.length+1)%2=1 by omega]
    simp [z,show (w.length+1)%2=1 by omega]

theorem subsiste (u : Serie A l p) (hn : n<l) (t : Cubiertas A p.b n)
    (g : Fidedigna V A) (h : alterna V (resto p 0)) (e : queda p n)
    (v : ternaria w) (o : w.length%2=1) (no : ¬Cubre 15 w) (hi : i≤n) :
    A.acepta (resto p i) w := by
  induction i with
  | zero => rw [acepta_impares g h v,decide_eq_true o]
  | succ i ih =>
    have b := u i (by omega) w v
    have x := ih (by omega)
    rw [resto,complementario] at x
    have c := eq_of_beq (List.all_eq_true.mp e i (List.mem_range.mpr hi))
    rcases b with a|a|a
    · simp [a] at x
    · exact (no (t i hi w v a)).elim
    rwa [← c]

theorem cubierto (u : Serie A l p) (hn : n<l) (t : Cubiertas A p.b n)
    (g : Fidedigna V A) (h : alterna V (resto p 0)) (e : queda p n)
    (s : E.fiel A) (f : ultimo p E n) : Exhaustivo 15 := by
  intro w v o
  apply Classical.byContradiction
  intro no
  have a := subsiste u hn t g h e v o no (Nat.le_refl _)
  have b := subsiste u hn t g h e (ternaria_vuelta v)
    (by simpa using o) (fun r => no r.girar) (Nat.le_refl _)
  simp only [ultimo,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at f
  obtain ⟨⟨⟨p0,a0⟩,a1⟩,a2⟩ := f
  rw [← a0] at b
  have y := s 0 p0 _ (ternaria_vuelta v) b
  rw [List.reverse_reverse,a1,complementario] at y
  rw [resto,complementario] at a
  have c := u n hn w v
  unfold Vale at c
  rw [a2] at c
  rcases c with b|b|b <;> simp [b] at *

end Particion592.Nucleo
#print axioms Particion592.Nucleo.cubierto
