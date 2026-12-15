import ProyectarFila

/-!
# Un subpedido con decoraciones para toda la consulta

Para cada número de posiciones auxiliares hay finitas máscaras y
finitas listas de etiquetas. El argumento de disyunción finita permite
fijar ambos datos antes de la respuesta numérica.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Tuplas

variable {A M G : Type} {μ : Ultrafilter A} {U : Ultrafilter ℕ}
  {p : Aux A (Option M)} {D : G → Adorno M} {F : G → Rama A}
  {n : ℕ} {L : Set (List G)}

def lenguaje (D : G → Adorno M) (L : Set (List G)) : Adorno (List M) :=
  fun s l => ∃ u ∈ L, decora D u s l

def pedidos (U : Ultrafilter ℕ) (μ : Ultrafilter A) (F : G → Rama A) (L : Set (List G)) :=
  elige L (fun t => ordinaria U μ (t.val.map F))

structure Subpedido (L : Set (List G)) (n : ℕ) where
  b : List Bool
  t : List G
  pertenece : t ∈ L
  largo : b.length=n
  cabe : cupo b=t.length

abbrev Corta (G : Type) (n : ℕ) := {l : List G // l.length≤n}

theorem finita_corta [Finite G] (n : ℕ) : Finite (Corta G n) := by
  classical
  let f : Corta G n → Fin n → Option G := fun l i => l.val[i.val]?
  let _ := Fintype.ofFinite G
  apply Finite.of_injective f
  intro x y e
  apply Subtype.ext
  apply List.ext_getElem?
  intro j
  by_cases h : j<n
  · exact congrFun e ⟨j,h⟩
  rw [List.getElem?_eq_none (x.property.trans (le_of_not_gt h)),
    List.getElem?_eq_none (y.property.trans (le_of_not_gt h))]

theorem cupo_le (b : List Bool) : cupo b≤b.length := by
  induction b with
  | nil => exact le_rfl
  | cons v b ih => cases v <;> simp only [cupo,List.length_cons] <;> omega

instance [Finite G] : Finite (Subpedido L n) := by
  let _ : Finite (Corta Bool n) := finita_corta n
  let _ : Finite (Corta G n) := finita_corta n
  let f : Subpedido L n → Corta Bool n × Corta G n := fun s =>
    (⟨s.b,s.largo.le⟩,⟨s.t,s.cabe.symm.le.trans ((cupo_le s.b).trans s.largo.le)⟩)
  apply Finite.of_injective f
  intro s t h
  obtain ⟨b,t1,_,_,_⟩ := s
  obtain ⟨a,u,_,_,_⟩ := t
  simp only [f,Prod.mk.injEq,Subtype.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

variable {W : Type 1} {E : Entorno W} {w : W} {K : List A → Lista → W → Prop}

theorem en_fila [Finite G] {l : List Bool} (len : cupo l=n)
    (e : Interpreta (Aux.consigna (Aux.cruda μ p l) (empaquetar ∘ reducir)) E
      (Paquete (lenguaje D L)) K w) :
    ∃ s : Subpedido L n, Interpreta (Aux.cruda μ p l) E (concuerda D s.t s.b) K w := by
  apply Interpreta.fijar (d:=fun s : Subpedido L n => concuerda D s.t s.b)
  refine eval_mono ?_ (eval_test (cuenta_cruda μ p l) e.consigna)
  rintro ⟨v,m⟩ _ t ⟨hm,r,a,z⟩
  change lenguaje D L (desplegar (empaquetar (reducir m))) r at a
  rw [vuelve] at a
  obtain ⟨u,hu,dec⟩ := a
  have h : m.length=n := hm.trans len
  let s : Subpedido L n :=
    ⟨mascara m,u,hu,(largo_mascara m).trans h,(cuenta_mascara m).trans (largo_decora dec).symm⟩
  exact ⟨r,⟨s,rfl,dec⟩,z⟩

theorem Traduce.en_respuesta [Finite G] (g : Traduce μ p D F)
    {m : ℕ} {j : List ℕ} (len : j.length=n) (ord : Rango 0 (m+1) j)
    (h : Interpreta (Aux.consigna (Aux.cruda μ p (distribuir (j++[m]))) (empaquetar ∘ reducir))
      E (Paquete (lenguaje D L)) K w) :
    ∃ s : Subpedido L n, (montar μ (s.t.map F) (Tuplas.elegir s.b j ++ [m])).eval E K w := by
  rw [distribuir_eq] at h
  obtain ⟨s,e⟩ := en_fila ((cuenta_plazas ord).trans len) h
  refine ⟨s,?_⟩
  rw [montar_eq]
  exact g.a_fila ord (s.largo.trans len.symm) s.cabe E K w e

theorem orden_fila (lib : U.toFilter ≤ atTop) (n : ℕ) :
    ∀ᶠ l : List ℕ in serie U (n+1),
      ∃ j m, l=j++[m] ∧ j.length=n ∧ Rango 0 (m+1) j := by
  filter_upwards [maximo U univ_mem n,creciente lib (n+1) 0] with l a b
  obtain ⟨j,m,len,_,rfl⟩ := a
  obtain ⟨ord,_,lt⟩ := List.pairwise_append.mp b.2.1
  refine ⟨j,m,rfl,len,ord,fun _ _ => Nat.zero_le _,?_⟩
  intro v hv
  have t : v<m := lt v hv m List.mem_cons_self
  omega

theorem Traduce.naturales [Finite G] (g : Traduce μ p D F) (lib : U.toFilter ≤ atTop)
    (L : Set (List G)) :
    Proyecta (Aux.natural U μ p) (Paquete (lenguaje D L)) (pedidos U μ F L) := by
  intro W E K w h
  rw [Aux.natural,eval] at h
  obtain ⟨n,h⟩ := h
  rw [eval] at h
  have z : ∃ᶠ l : List ℕ in serie U (n+1+1),
      ∃ s : Subpedido L (n+1),
        (montar μ (s.t.map F) (Tuplas.elegir (s.b++[true]) l)).eval E K w := by
    refine (h.and_eventually (orden_fila lib (n+1))).mono ?_
    rintro l ⟨hl,j,m,rfl,len,ord⟩
    obtain ⟨s,b⟩ := g.en_respuesta len ord hl
    exact ⟨s,by rwa [conserva_ultimo _ _ _ (s.largo.trans len.symm)]⟩
  obtain ⟨s,ev⟩ := frequently_exists.mp z
  rw [pedidos,eval]
  refine ⟨⟨s.t,s.pertenece⟩,?_⟩
  change ∃ᶠ t : List ℕ in serie U ((s.t.map F).length+1), (montar μ (s.t.map F) t).eval E K w
  apply Ultrafilter.frequently_iff_eventually.mpr
  have eq := marginal U (s.b++[true])
  rw [List.length_append,s.largo,List.length_singleton,cupo_ultimo,s.cabe] at eq
  rw [List.length_map,← eq]
  exact Ultrafilter.mem_map.mpr (Ultrafilter.frequently_iff_eventually.mp ev)

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Traduce.naturales
