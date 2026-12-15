import Reflejo

/-!
# Prefijos comunes de ejecuciones con tres vértices

La restricción a un vértice conserva también el conjunto de parejas que
observa su marca. Si cada restricción de una ejecución legal es inicial
en el registro correspondiente de otra, toda la ejecución es inicial.
La prolongación testigo puede ser distinta en cada etapa.
-/
namespace Particion592.Prefijos
open Reflejo

structure Evento where
  actor : Actor
  finaliza : Bool
  cede : Actor → Bool

abbrev Historia := List Evento

structure Estado where
  vivo : Actor → Bool
  turno : Actor → Actor → Actor

def menor (i j : Actor) := if i≤j then i else j
def mayor (i j : Actor) := if i≤j then j else i
theorem menor_sim (i j : Actor) : menor j i = menor i j := by
  revert i j; decide
theorem mayor_sim (i j : Actor) : mayor j i = mayor i j := by
  revert i j; decide

def inicial : Estado := ⟨fun _ => true, menor⟩

def Estado.toca (s : Estado) (i : Actor) : Prop :=
  s.vivo i = true ∧ ∀ j, j≠i → s.vivo j = true → s.turno (menor i j) (mayor i j) = i

def Estado.legal (s : Estado) (e : Evento) :=
  s.toca e.actor ∧ (e.finaliza=true ∨ ∃ j, j≠e.actor ∧ s.vivo j=true ∧ e.cede j=true)

def Estado.cerrado (s : Estado) := ∀ j, s.vivo j=false

def trasladar (s : Estado) (e : Evento) : Estado where
  vivo j := if e.actor=j then !e.finaliza else s.vivo j
  turno i j :=
    if i=e.actor ∧ (e.finaliza || e.cede j) then j
    else if j=e.actor ∧ (e.finaliza || e.cede i) then i
    else s.turno i j

def despues (s : Estado) (l : Historia) := l.foldl trasladar s

inductive Lectura : Estado → Historia → Prop where
  | vacia (s : Estado) : Lectura s []
  | mas {s : Estado} {e : Evento} {l : Historia} :
      s.legal e → Lectura (trasladar s e) l → Lectura s (e::l)

def ver (i : Actor) (l : Historia) := l.filter fun e => decide (e.actor=i)

def locales (p q : Historia) := ∀ i, ∃ z, ver i q = ver i p ++ z

def total (s : Estado) (l : Historia) := Lectura s l ∧ (despues s l).cerrado

variable {i j : Actor} {s : Estado} {p q : Historia} {e f : Evento}

theorem unico (a : s.toca i) (b : s.toca j) : i=j := by
  by_cases h : i=j
  · exact h
  have u := a.2 j (Ne.symm h) b.1
  have v := b.2 i h a.1
  rw [menor_sim i j,mayor_sim i j] at v
  exact u.symm.trans v

theorem cabeza (a : s.legal e) (b : s.legal f) (k : locales (e::p) (f::q)) : e=f := by
  have u := unico a.1 b.1
  obtain ⟨z,r⟩ := k e.actor
  simp only [ver,List.filter_cons,u,decide_true,↓reduceIte,List.cons_append,
    List.cons.injEq] at r
  exact r.1.symm

theorem cancelar (h : locales (e::p) (e::q)) : locales p q := by
  intro i
  obtain ⟨z,r⟩ := h i
  refine ⟨z,?_⟩
  by_cases v : e.actor=i
  · simpa [ver,v] using r
  simpa [ver,v] using r

theorem prefijo (a : Lectura s p) (b : Lectura s q) (k : locales p q) :
    ∃ l, q=p++l ∧ Lectura (despues s p) l := by
  induction a generalizing q with
  | vacia => exact ⟨_,rfl,b⟩
  | @mas s e p v _ ih =>
    cases b with
    | vacia =>
      obtain ⟨z,h⟩ := k e.actor
      simp [ver] at h
    | @mas _ f q w t =>
      obtain rfl := cabeza v w k
      obtain ⟨l,h,g⟩ := ih t (cancelar k)
      exact ⟨l,by rw [h,List.cons_append],g⟩

theorem sin_ciclo (a : Lectura s p) (b : total s q) (k : locales p q) :
    (despues s p).cerrado ∨ ∃ i, (despues s p).toca i := by
  obtain ⟨l,rfl,h⟩ := prefijo a b.1 k
  cases h with
  | vacia => left;simpa using b.2
  | mas h _ => exact .inr ⟨_,h.1⟩

/-- Cada vértice tiene un estado local con una relación de descenso bien
fundada. El procedimiento de respuesta solo debe dar un paso cuando le
corresponde el turno. Se permiten pasos que no emiten ninguna marca. -/
structure Ejecucion (P : Type u) (T : Type v) (V : Type w) (G : V → V → Prop) where
  avance : T → T → Prop
  termina : WellFounded avance
  estado : P → Actor → T
  inicio : P
  historia : P → Historia
  conserva : P → Prop
  base : conserva inicio
  propia : ∀ p, conserva p → Lectura inicial (historia p)
  prolongable : ∀ p, conserva p → ∃ q, total inicial q ∧ locales (historia p) q
  realiza : ∀ p, conserva p → ∀ i, (despues inicial (historia p)).toca i →
    ∃ q, conserva q ∧ avance (estado q i) (estado p i) ∧ ∀ j, j≠i → estado q j=estado p j
  punto : P → Actor → V
  pareja : ∀ p, conserva p → (despues inicial (historia p)).cerrado →
    ∀ i j, i<j → G (punto p i) (punto p j)

namespace Ejecucion
variable {P : Type u} {T : Type v} {V : Type w} {G : V → V → Prop}
variable (E : Ejecucion P T V G)

private theorem terminar (x y z : T) (p : P) (hp : E.conserva p)
    (a : E.estado p 0=x) (b : E.estado p 1=y) (c : E.estado p 2=z) :
    ∃ q, E.conserva q ∧ (despues inicial (E.historia q)).cerrado := by
  induction x using E.termina.induction generalizing y z p with
  | h x ix =>
    induction y using E.termina.induction generalizing z p with
    | h y iy =>
      induction z using E.termina.induction generalizing p with
      | h z iz =>
        obtain ⟨l,u,v⟩ := E.prolongable p hp
        rcases sin_ciclo (E.propia p hp) u v with t|⟨i,t⟩
        · exact ⟨p,hp,t⟩
        obtain ⟨q,hq,g,j⟩ := E.realiza p hp _ t
        have k : i=0 ∨ i=1 ∨ i=2 := by
          simp only [Fin.ext_iff]
          change i.val=0 ∨ i.val=1 ∨ i.val=2
          omega
        rcases k with rfl|rfl|rfl
        · rw [a] at g
          exact ix _ g _ _ q hq rfl rfl rfl
        · rw [b] at g
          exact iy _ g _ q hq ((j _ (by decide)).trans a) rfl rfl
        · rw [c] at g
          exact iz _ g q hq ((j _ (by decide)).trans a) ((j _ (by decide)).trans b) rfl

include E in
theorem triangulo : ∃ a b c, G a b ∧ G a c ∧ G b c := by
  obtain ⟨p,h,k⟩ := E.terminar _ _ _ E.inicio E.base rfl rfl rfl
  have t := E.pareja p h k
  exact ⟨_,_,_,t 0 1 (by decide),t 0 2 (by decide),t 1 2 (by decide)⟩

end Ejecucion
end Particion592.Prefijos
#print axioms Particion592.Prefijos.prefijo
#print axioms Particion592.Prefijos.Ejecucion.triangulo
