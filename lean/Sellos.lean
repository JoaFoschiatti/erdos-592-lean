import Armar

/-!
# Numerar los eventos de una guía y conservar las dos proyecciones
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

def sellos : Nat → Partes → Lista
  | _,[] => []
  | n,p::t => notar n p.datos ++ sellos (n+1) t

def acotadasPor (x y : Senal) :=
  x.tiempo < y.tiempo ∨ (privada x.evento ∧ privada y.evento ∧ eje x.evento=eje y.evento ∧
    x.tiempo=y.tiempo)

def reparto (i : Actor) (l : Lista) := l.filter (fun z => decide (z.evento.actor=i))
def entrega (j : Actor) (l : Lista) :=
  l.filter (fun z => z.evento.finaliza || z.evento.cede j)

variable {p : Parte} {t : Partes} {s r : Lista} {n : Nat} {z u : Senal} {e f : Evento}
  {i j : Actor}

theorem sellos_sin_tiempo (n : Nat) (t : Partes) :
    (sellos n t).map Senal.evento=concatenar t := by
  induction t generalizing n with
  | nil => rfl
  | cons a t ih =>
    rw [sellos,List.map_append,ih,concat_cons]
    simp [notar,Function.comp_def]

theorem sello_hora (m : z ∈ sellos n t) : n≤z.tiempo ∧ z.tiempo<n+t.length := by
  induction t generalizing n with
  | nil => contradiction
  | cons p t ih =>
    rw [sellos,List.mem_append] at m
    rw [List.length_cons]
    rcases m with h|h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      simp
    obtain ⟨a,b⟩ := ih h
    omega

theorem mismo_bloque (n : Nat) (p : Parte) : (notar n p.datos).Pairwise acotadasPor := by
  have v := p.vale
  cases h : p.clase with
  | fija z =>
    rw [h] at v
    rw [show p.datos=[z] from v.2]
    exact .cons (by simp) .nil
  | libre k =>
    rw [h] at v
    have m : ∀ e ∈ p.datos, privada e ∧ eje e=k := v.2
    unfold notar
    rw [List.pairwise_map]
    generalize p.datos=l at m ⊢
    induction l with
    | nil => exact .nil
    | cons e s ih =>
      obtain ⟨a,t⟩ := List.forall_mem_cons.mp m
      exact .cons (fun f hf => .inr ⟨a.1,(t f hf).1,a.2.trans (t f hf).2.symm,rfl⟩) (ih t)

theorem horas_en_orden (n : Nat) (t : Partes) : (sellos n t).Pairwise acotadasPor := by
  induction t generalizing n with
  | nil => exact .nil
  | cons p t ih =>
    rw [sellos,List.pairwise_append]
    refine ⟨mismo_bloque _ _,ih _,?_⟩
    intro z hz u hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact .inl (sello_hora hu).1

theorem ve_turno (h : i≠j) (a : e.actor=i) :
    mira (par i j) e = (e.finaliza || e.cede j) := by
  rcases tres i with rfl|rfl|rfl <;> rcases tres j with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | simp [mira,par,aparece_par,a]

theorem por_lector (h : i≠j) (n : Nat) (l : Historia) :
    entrega j (reparto i (notar n l)) = notar n (ver i (l.filter (mira (par i j)))) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases a : e.actor=i
    · have e' := ve_turno h a
      unfold entrega reparto notar ver at *
      simp only [List.map_cons,List.filter_cons,e',a,decide_true,↓reduceIte]
      split <;> simp only [List.filter_cons,a,decide_true,↓reduceIte,List.map_cons,ih]
    unfold entrega reparto notar ver at *
    cases q : mira (par i j) e <;> simp [a,q,ih]

theorem pareja_lista (h : i≠j) (n : Nat) (t : Partes) :
    entrega j (reparto i (sellos n t))=lista i j n t := by
  induction t generalizing n with
  | nil => rfl
  | cons p t ih =>
    rw [sellos,lista_cons]
    have r (l k : Lista) : entrega j (reparto i (l++k)) =
        entrega j (reparto i l) ++ entrega j (reparto i k) := by
      simp only [reparto,entrega,List.filter_append]
    rw [r,ih,por_lector h]
    rfl

theorem ve_privada (pr : privada e) (a : e.actor=i) {j : Actor} (h : j≠i) :
    e.cede j=true ↔ eje e=par i j := by
  have m : e.finaliza=false := by
    subst i
    obtain ⟨i,b,c⟩ := e
    cases b
    · rfl
    rcases tres i with rfl|rfl|rfl <;> simp [privada,vistas,uno,aparece_par] at pr
  have q : mira (eje e) e=true := by
    unfold eje
    cases a0 : mira 0 e <;> cases a1 : mira 1 e <;> simp [a0,a1]
    have u := pr
    unfold privada vistas uno at u
    simp [mira] at a0 a1 ⊢
    simp [a0,a1] at u
    exact u
  constructor
  · exact fun u => un_solo_eje pr (par_ve (Ne.symm h) a u)
  intro u
  rw [u,ve_turno (Ne.symm h) a,m] at q
  exact q

theorem privada_sola (a : e.actor=i) (pr : privada e) : Solo (izq i) (der i) ⟨n,e⟩ := by
  have d : ∀ i : Actor, par i (izq i) ≠ par i (der i) := by decide
  have l := ve_privada pr a (Ne.symm (vecinos i).1)
  have r := ve_privada pr a (Ne.symm (vecinos i).2.1)
  have m : eje e=par i (izq i) ∨ eje e=par i (der i) := by
    have u := pr
    unfold privada vistas uno at u
    by_cases p : aparece_par e 0 1
    · have z := un_solo_eje pr (k:=0) (by simp [mira,p])
      have q : i=0 ∨ i=1 := by simpa [aparece_par,a] using
        (show e.actor=0 ∨ e.actor=1 from p.imp And.left And.left)
      rcases q with rfl | rfl <;> exact .inl z
    by_cases q : aparece_par e 0 2
    · have z := un_solo_eje pr (k:=1) (by simp [mira,q])
      have t : i=0 ∨ i=2 := by rw [← a];exact q.imp And.left And.left
      rcases t with rfl | rfl
      · exact .inr z
      exact .inl z
    have t : aparece_par e 1 2 := by by_contra v; simp [p,q,v] at u
    have z := un_solo_eje pr (k:=2) (by simp [mira,t])
    have g : i=1 ∨ i=2 := by rw [← a];exact t.imp And.left And.left
    rcases g with rfl|rfl <;> exact .inr z
  rcases m with t|t
  · exact .inl ⟨l.mpr t,Bool.eq_false_iff.mpr (fun g => d i (t.symm.trans (r.mp g)))⟩
  exact .inr ⟨Bool.eq_false_iff.mpr (fun g => d i ((l.mp g).symm.trans t)),r.mpr t⟩

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.pareja_lista
#print axioms Particion592.Interaccion.Arboles.privada_sola
