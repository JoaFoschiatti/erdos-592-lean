import Coste

/-!
# Descomposición en bloques de eventos

Cada terminación o doble real constituye un bloque propio. Entre estos
bloques, dos marcas simples contiguas son siempre de la misma pareja.
La longitud de la lista de bloques queda acotada aunque las listas de
marcas de cada una de las parejas tengan longitud arbitraria.
-/
namespace Particion592.Prefijos

open Reflejo

-- Los índices 0, 1, 2 de las parejas significan AB, AC, BC.
def mira (k : Actor) (e : Evento) :=
  if k=0 then decide (aparece_par e 0 1) else
  if k=1 then decide (aparece_par e 0 2) else decide (aparece_par e 1 2)

def eje (e : Evento) : Actor := if mira 0 e then 0 else if mira 1 e then 1 else 2

def privada (e : Evento) := vistas e=1

instance (e : Evento) : Decidable (privada e) := by unfold privada;infer_instance

theorem un_solo_eje {e : Evento} (h : privada e) {k : Actor} (u : mira k e) : eje e=k := by
  unfold privada vistas uno at h
  unfold eje mira
  unfold mira at u
  rcases tres k with rfl|rfl|rfl <;> simp only [↓reduceIte] at u ⊢ <;>
    by_cases a : aparece_par e 0 1 <;>
    by_cases b : aparece_par e 0 2 <;>
    by_cases c : aparece_par e 1 2 <;> simp_all

def par (a b : Actor) : Actor :=
  if a.val+b.val=1 then 0 else if a.val+b.val=2 then 1 else 2

variable {a b c : Actor} {s : Diario} {e f : Evento} {p : Estado}

theorem par_sim (i j : Actor) : par i j=par j i := by simp only [par,Nat.add_comm i.val j.val]

theorem par_ve (h : a ≠ b) (act : e.actor=a) (y : e.cede b) :
    mira (par a b) e := by
  rcases tres a with rfl|rfl|rfl <;> rcases tres b with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | (simp [par,mira,aparece_par,act,y])

theorem conoce (v : a≠b) {k : Nat} (h : privada (evento a ((b,k)::s))) :
    eje (evento a ((b,k)::s))=par a b :=
  un_solo_eje h (par_ve v rfl (by simp [evento,primero]))

theorem regreso (ab : a≠b) (bc : b≠c) {i j : Nat}
    (h : privada (evento a ((b,i)::(c,j)::s))) : c=a := by
  apply Classical.byContradiction
  intro ne
  have u := conoce ab h
  have k : eje (evento a ((b,i)::(c,j)::s))=par a c :=
    un_solo_eje h (par_ve (Ne.symm ne) rfl (by simp [evento,primero,Ne.symm ab,bc]))
  have v := u.symm.trans k
  have n : ∀ a b c : Actor, a≠b → b≠c → c≠a → par a b ≠ par a c := by decide
  exact n _ _ _ ab bc ne v

theorem simple_y_no_fin (g : p.legal e) (l : privada e) : e.finaliza=false := by
  have u := numero_evento g
  unfold privada at l
  cases h : e.finaliza with
  | false => rfl
  | true => rw [h] at u;simp only [Bool.toNat_true] at u;omega

def Sucesion : Historia → Prop
  | [] => True
  | [_] => True
  | a::b::l => (privada a → privada b → eje a=eje b) ∧ Sucesion (b::l)

theorem alternancias (h : cambios s) : Sucesion (anotar s) := by
  induction s with
  | nil => exact True.intro
  | cons a s ih =>
    cases s with
    | nil => exact True.intro
    | cons b s =>
      have v : a.1≠b.1 ∧ cambios (b::s) := h
      refine ⟨?_,ih v.2⟩
      intro p q
      obtain ⟨i,n⟩ := a
      obtain ⟨j,m⟩ := b
      cases s with
      | nil =>
        have z : ∀ i : Actor, ¬privada (evento i []) := by decide
        exact (z _ q).elim
      | cons c t =>
        obtain ⟨k,g⟩ := c
        have ab : i≠j := v.1
        have bc : j≠k := v.2.1
        have eq := regreso ab bc p
        rw [conoce ab p,conoce bc q,eq,par_sim i j]

def cortes (l : Historia) := dobles l + finales l

theorem peso (h : p.legal e) : marcaDoble e + e.finaliza.toNat =
    if privada e then 0 else 1 := by
  have t := numero_evento h
  have z : vistas e ≤ 2 := by
    obtain ⟨a,b,c⟩ := e
    rcases tres a with rfl|rfl|rfl <;>
      simp [vistas,uno,aparece_par] <;> split <;> split <;> omega
  by_cases q : privada e
  · rw [ite_eq_left q];unfold privada at q;omega
  rw [ite_eq_right q];unfold privada at q;omega

def inicioSimple : Historia → Nat
  | [] => 0
  | e::_ => if privada e then 1 else 0

inductive Clase where
  | libre (k : Actor)
  | fija (e : Evento)

def corresponde : Clase → Historia → Prop
  | .libre k, l => l≠[] ∧ ∀ e ∈ l, privada e ∧ eje e=k
  | .fija e, l => ¬privada e ∧ l=[e]

structure Parte where
  clase : Clase
  datos : Historia
  vale : corresponde clase datos

def concatenar (t : List Parte) := t.flatMap Parte.datos

theorem concat_cons (a : Parte) (t : List Parte) :
    concatenar (a::t) = a.datos ++ concatenar t := rfl

theorem sin_vacio (p : Parte) : p.datos≠[] := by
  obtain ⟨k,l,v⟩ := p
  cases k with
  | libre => exact v.1
  | fija e => exact fun h => List.cons_ne_nil e [] (v.2.symm.trans h)

theorem juntar_privadas {l : Historia} (a : privada e) (b : privada f)
    (same : eje e=eje f) (t : List Parte) (ht : concatenar t=f::l) :
    ∃ r, concatenar r=e::f::l ∧ r.length=t.length := by
  cases t with
  | nil => contradiction
  | cons u g =>
    have v := sin_vacio u
    obtain ⟨c,x,h⟩ := u
    cases x with
    | nil => exact (v rfl).elim
    | cons k s =>
      change (k::s) ++ concatenar g=f::l at ht
      obtain ⟨rfl,rfl⟩ := List.cons.inj ht
      cases c with
      | fija z =>
        have q := (List.cons.inj h.2).1
        subst z
        exact (h.1 b).elim
      | libre j =>
        have v : corresponde (.libre j) (e::k::s) := by
          refine ⟨List.cons_ne_nil _ _,?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact ⟨a,same.trans (h.2 k List.mem_cons_self).2⟩
          exact h.2 y hy
        exact ⟨⟨.libre j,e::k::s,v⟩::g,rfl,rfl⟩

theorem dividir {l : Historia} (h : Lectura p l) (s : Sucesion l) :
    ∃ t, concatenar t=l ∧ t.length ≤ 2*cortes l + inicioSimple l := by
  induction h with
  | vacia => exact ⟨[],rfl,Nat.le_refl 0⟩
  | @mas p e l a _ ih =>
    have q : Sucesion l := by
      cases l with
      | nil => trivial
      | cons => exact s.2
    obtain ⟨t,ht,le⟩ := ih q
    have c : cortes (e::l) = cortes l + (if privada e then 0 else 1) := by
      rw [← peso a]
      simp only [cortes,dobles,finales,List.map_cons,List.sum_cons]
      omega
    by_cases u : privada e
    · rw [c,ite_eq_left u,inicioSimple,ite_eq_left u]
      by_cases j : inicioSimple l=0
      · have v : corresponde (.libre (eje e)) [e] := by
          refine ⟨List.cons_ne_nil _ _,fun _ hw => ?_⟩
          obtain rfl := List.mem_singleton.mp hw
          exact ⟨u,rfl⟩
        refine ⟨⟨.libre (eje e),[e],v⟩::t,?_,by rw [List.length_cons];omega⟩
        rw [concat_cons,ht];rfl
      cases l with
      | nil => exact (j rfl).elim
      | cons f l =>
        have b : privada f := by
          by_cases b : privada f
          · exact b
          exact (j (by rw [inicioSimple,ite_eq_right b])).elim
        obtain ⟨r,w,k⟩ := juntar_privadas u b (s.1 u b) t ht
        rw [inicioSimple,ite_eq_left b] at le
        exact ⟨r,w,by omega⟩
    · rw [c,ite_eq_right u,inicioSimple,ite_eq_right u]
      refine ⟨⟨.fija e,[e],u,rfl⟩::t,?_,?_⟩
      · rw [concat_cons,ht];rfl
      have bound : inicioSimple l ≤ 1 := by
        cases l with
        | nil => exact Nat.zero_le _
        | cons x v => rw [inicioSimple];by_cases l : privada x <;> simp [l]
      rw [List.length_cons]
      omega

theorem por_bloques {x y z : List Nat} {D : Nat} (h : compatible x y z D) :
    ∃ (s : Diario) (t : List Parte), vista 0 1 x s ∧ vista 0 2 y s ∧ vista 1 2 z s ∧
      total inicial (anotar s) ∧ concatenar t=anotar s ∧ t.length≤2*D+7 := by
  obtain ⟨s,w,c,_,a,b,u,v⟩ := ejecucion_de_tres h
  obtain ⟨t,k,l⟩ := dividir w.1 (alternancias c)
  refine ⟨s,t,a,b,u,w,k,?_⟩
  have num : finales (anotar s)=3 := by
    have r := arranque a b u
    rw [suma_finales,vivos,← r.1,← r.1,← r.1]
    rfl
  have poca : inicioSimple (anotar s) ≤ 1 := by
    cases anotar s with
    | nil => exact Nat.zero_le _
    | cons x v => rw [inicioSimple];by_cases l : privada x <;> simp [l]
  unfold cortes at l
  omega

end Particion592.Prefijos
#print axioms Particion592.Prefijos.por_bloques
