import Sectores

/-!
# La ejecución exterior con marcas en los dos árboles

Para m marcas por árbol se concatenan m vueltas de AB, m de CA y m
de BC. Al proyectar, ciertos sectores se reducen a un único tramo,
que ocupa siempre una posición de altura libre.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

def guionExt (x y : List Nat) :=
  sector 0 1 (1::x) (1::y) ++ (sector 2 0 (1::y) (x++[1]) ++ sector 1 2 (x++[1]) (y++[1]))

def Acuerdo (i j : Actor) (x y : List Nat) (s : Diario) :=
  ∃ m n p q, Reduce (observar i j s) (sector i j (m::(x++[p])) (n::(y++[q])))

variable {i j : Actor} {x y : List Nat} {s : Diario} {a b : Forma3}

theorem medidas_exteriores (h : Acuerdo i j (guia3 a) (guia3 b) s)
    (le : (guia3 a).length=(guia3 b).length) (e : i≠j) :
    recorreForma s (some a) i j ∧ recorreForma s (some b) j i := by
  obtain ⟨m,n,p,q,r⟩ := h
  have len : (m::(guia3 a ++[p])).length=(n::(guia3 b ++[q])).length := by simp [le]
  obtain ⟨u,v⟩ := sector_medidas e len
  unfold recorreForma
  rw [observar_sim s j i,reducir_medidas r,reducir_medidas r,u,v]
  exact ⟨⟨m,by rw [← List.cons_append,List.dropLast_concat]⟩,
    ⟨n,by rw [← List.cons_append,List.dropLast_concat]⟩⟩

theorem Acuerdo.empieza (h : Acuerdo i j x y s) :
    primero i j s=i ∧ tiene i s ∧ tiene j s := by
  obtain ⟨m,n,p,q,r⟩ := h
  rw [quitar_otro s i j,primera_reducida r]
  refine ⟨by simp [sector,primero],tiene_original (i:=i) (j:=j) ?_,
    tiene_original (i:=i) (j:=j) ?_⟩ <;> rw [contiene_reducida r] <;> simp [sector,tiene]

theorem Acuerdo.largo (h : Acuerdo i j x y s) (eq : x.length=y.length) (ne : i≠j) :
    bloques (observar i j s)=2*(x.length+2) := by
  obtain ⟨m,n,p,q,r⟩ := h
  have t : (m::(x++[p])).length=(n::(y++[q])).length := by simp [eq]
  rw [por_uniones r,alterna_bloques (sector_alterna _ _ t) ne,sector_largo _ _ t]
  simp

theorem sectores (e : x.length=y.length) :
    Acuerdo 0 1 x y (guionExt x y) ∧ Acuerdo 0 2 x y (guionExt x y) ∧
      Acuerdo 1 2 x y (guionExt x y) := by
  have a : (1::x).length=(1::y).length := by simp [e]
  have b : (1::y).length=(x++[1]).length := by simp [e]
  have c : (x++[1]).length=(y++[1]).length := by simp [e]
  obtain ⟨p,hp⟩ := sucesivas_unir 0 (x:=x++[1]) (by simp)
  obtain ⟨q,hq⟩ := sucesivas_unir 1 (x:=x++[1]) (by simp)
  obtain ⟨r,hr⟩ := sucesivas_unir 0 (x:=1::x) (by simp)
  obtain ⟨t,ht⟩ := sucesivas_unir 2 (x:=y++[1]) (by simp)
  obtain ⟨u,hu⟩ := sucesivas_unir 1 (x:=1::y) (by simp)
  obtain ⟨v,hv⟩ := sucesivas_unir 2 (x:=1::y) (by simp)
  refine ⟨?_,?_,?_⟩
  · refine ⟨1,1,p,q,?_⟩
    rw [guionExt,observar_append,observar_append,sector_propio,
      sector_der (i:=2) (j:=0) (k:=1) b (by decide) (by decide),
      observar_sim _ 0 1,sector_izq (i:=1) (j:=2) (k:=0) c (by decide) (by decide),
      ← List.cons_append,← List.cons_append,sector_ultimo _ _ a]
    exact reducir_previo _ (reducir_juntos hp hq)
  · refine ⟨r,1,1,t,?_⟩
    rw [guionExt,observar_append,observar_append,
      sector_izq (i:=0) (j:=1) (k:=2) a (by decide) (by decide),
      observar_sim _ 0 2,sector_propio,observar_sim _ 0 2,
      sector_der (i:=1) (j:=2) (k:=0) c (by decide) (by decide),
      ← List.cons_append (a:=1) (as:=y) (bs:=[t]),← sector_girar _ _ b.symm]
    exact reducir_juntos hr (reducir_previo _ ht)
  · refine ⟨u,v,1,1,?_⟩
    rw [guionExt,observar_append,observar_append,
      sector_der (i:=0) (j:=1) (k:=2) a (by decide) (by decide),
      observar_sim _ 1 2,sector_izq (i:=2) (j:=0) (k:=1) b (by decide) (by decide),
      sector_propio,sector]
    exact reducir_juntos hu (reducir_anexar hv _)

theorem inicio_tres (a : Acuerdo 0 1 x y s) (b : Acuerdo 0 2 x y s)
    (c : Acuerdo 1 2 x y s) : Concuerda Prefijos.inicial s := by
  obtain ⟨u,t0,t1⟩ := a.empieza
  obtain ⟨v,_,t2⟩ := b.empieza
  have w := c.empieza.1
  constructor
  · intro i
    rcases tres i with rfl|rfl|rfl <;> first | exact t0.symm | exact t1.symm | exact t2.symm
  intro i j ne _ _
  rcases tres i with rfl|rfl|rfl <;> rcases tres j with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | exact u.symm | exact v.symm | exact w.symm |
      (rw [primero_sim];first | exact u.symm | exact v.symm | exact w.symm)

theorem largo_exterior (e : x.length=y.length) :
    (guionExt x y).length=6*(x.length+1) := by
  have a : (1::x).length=(1::y).length := by simp [e]
  have b : (1::y).length=(x++[1]).length := by simp [e]
  have c : (x++[1]).length=(y++[1]).length := by simp [e]
  rw [guionExt,List.length_append,List.length_append,sector_largo _ _ a,
    sector_largo _ _ b,sector_largo _ _ c]
  simp
  omega

theorem cambia_sector (ne : i≠j) (e : x.length=y.length) (c : cambios s)
    (v : cabezaDe s≠some j) : cambios (sector i j x y++s) := by
  induction x generalizing y with
  | nil => exact c
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      have n : cabezaDe (sector i j x y++s)≠some j := by
        cases x <;> cases y <;> first | exact v | simp [cabezaDe,sector,ne]
      have t := ih (y:=y) (Nat.succ.inj e)
      refine ⟨ne,?_⟩
      change cambios ((j,b)::(sector i j x y++s))
      generalize sector i j x y++s = l at n t ⊢
      cases l with
      | nil => trivial
      | cons z l =>
        have m : z.1 ≠ j := by simpa [cabezaDe] using n
        exact ⟨Ne.symm m,t⟩

theorem cambios_ext (e : x.length=y.length) : cambios (guionExt x y) := by
  have a : (1::x).length=(1::y).length := by simp [e]
  have b : (1::y).length=(x++[1]).length := by simp [e]
  have c : (x++[1]).length=(y++[1]).length := by simp [e]
  have g := cambia_sector (i:=1) (j:=2) (s:=[]) (by decide) c trivial (by decide)
  rw [List.append_nil] at g
  have u := cambia_sector (i:=2) (j:=0) (by decide) b g (by
    cases x <;> cases y <;> simp [sector,cabezaDe])
  exact cambia_sector (i:=0) (j:=1) (by decide) a u (by
    cases x <;> simp [sector,cabezaDe])

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.sectores
#print axioms Particion592.Interaccion.Arboles.cambios_ext
