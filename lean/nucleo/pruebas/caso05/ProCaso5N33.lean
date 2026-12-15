import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg33extra : Nat := tomaNumero% "datos/P5-33.extra"
noncomputable def pg33M : Mundo := presenta baseL 33 pg33extra

private noncomputable def pg33G : Grupo := tomaGrupo% "datos/P5-33.serie"
private theorem pg33Gf0 : pg33G.t.bien pg33M.n pg33M.w := by decide +kernel
private theorem pg33Gf1 : buscar pg33M pg33G.b pg33G.mascara pg33G.t.a pg33G.d.a pg33G.a := by decide +kernel
private theorem pg33Gf2 : buscar pg33M pg33G.b pg33G.mascara pg33G.t.b pg33G.d.b pg33G.l := by decide +kernel
private theorem pg33Gf3 : buscar pg33M pg33G.b pg33G.mascara pg33G.t.c pg33G.d.c pg33G.c := by decide +kernel
private theorem pg33Gf4 : enlaza pg33M pg33G.t pg33G.d 1 pg33G.u := by decide +kernel
private theorem pg33Gf5 : enlaza pg33M pg33G.t pg33G.d 2 pg33G.v := by decide +kernel
private theorem pg33Gf6 : enlaza pg33M pg33G.t pg33G.d 3 pg33G.w := by decide +kernel
private theorem reglaspg33G : Reglas pg33M pg33G :=
  ⟨pg33Gf0,pg33Gf1,pg33Gf2,pg33Gf3,pg33Gf4,pg33Gf5,pg33Gf6⟩

private noncomputable def pg33F : Placa := tomaPlaca% "datos/P5-33.placa"
private theorem pg33Ff0 : pg33F.normal := by decide +kernel
private theorem pg33Ff1 : sinLetras pg33F.n pg33F.nodos := by decide +kernel
private theorem pg33Ff2 : pg33F.giros := by decide +kernel
private theorem pg33Ff3 : seguidas pg33F.m pg33F.nodos pg33F.cola pg33F.reforzar := by decide +kernel
private theorem pg33Ff4 : presenteEn pg33F.n pg33F.nodos pg33F.pago pg33F.acierto := by decide +kernel
private theorem pg33Ff5 : presenteEn pg33F.n pg33F.nodos pg33F.falta pg33F.fallo := by decide +kernel
private theorem pg33Ff6 : buscar pg33M pg33G.b pg33G.mascara pg33F.idiomas pg33F.destinos pg33F.busqueda := by decide +kernel
private theorem pg33Ff7 : saltos pg33M pg33F.n pg33F.nodos pg33F.falta pg33F.idiomas pg33F.destinos := by decide +kernel
private theorem pg33Ff8 : bordes pg33M.n pg33F.n pg33G.t pg33F.nodos pg33F.pago pg33F.cola := by decide +kernel
private theorem pg33Ff9 : pg33F.publica := by decide +kernel
private theorem listapg33F : Lista pg33M pg33G pg33F :=
  ⟨pg33Ff0,pg33Ff1,pg33Ff2,pg33Ff3,pg33Ff4,pg33Ff5,pg33Ff6,pg33Ff7,pg33Ff8,pg33Ff9⟩

private noncomputable def pg33T : TablaProducto := tomaProducto% "datos/P5-33.prod"
private theorem pg33Tf0 : pg33M.w=28 := by decide +kernel
private theorem pg33Tf1 : acaba pg33M.n pg33T.t := by decide +kernel
private theorem pg33Tf2 : registro pg33M.m pg33T.inicio.cant pg33T.t pg33T.inicio.datos := by decide +kernel
private theorem pg33Tf3 : indica pg33M.m pg33T.lista pg33T.inicio.control := by decide +kernel
private theorem pg33Tf4 : carga pg33M.m pg33T.lista pg33T.t pg33T.v pg33T.completar := by decide +kernel
private theorem pg33Tf5 : buscar pg33M pg33T.b pg33T.mascara pg33T.t.a pg33T.d.x pg33T.da := by decide +kernel
private theorem pg33Tf6 : buscar pg33M pg33T.b pg33T.mascara pg33T.t.b pg33T.d.y pg33T.db := by decide +kernel
private theorem pg33Tf7 : enLetra pg33M pg33T.t pg33T.d 1 pg33T.uno := by decide +kernel
private theorem pg33Tf8 : enLetra pg33M pg33T.t pg33T.d 2 pg33T.dos := by decide +kernel
private theorem pg33Tf9 : enLetra pg33M pg33T.t pg33T.d 3 pg33T.tres := by decide +kernel
private theorem pg33Tf10 : porTres pg33M pg33T.t pg33T.v pg33T.d pg33T.separador := by decide +kernel
private theorem prodpg33T : Probada pg33M pg33T :=
  ⟨pg33Tf0,pg33Tf1,pg33Tf2,pg33Tf3,pg33Tf4,pg33Tf5,pg33Tf6,pg33Tf7,pg33Tf8,pg33Tf9,pg33Tf10⟩

private noncomputable def pg33Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-33-0.ped"
private theorem okpg33Y0 : pg33Y0.todas
    (Testigo.ver columnas pg33F.carta pg33T.inicio sinGiros) := by decide +kernel

private noncomputable def pg33Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-33-1.ped"
private theorem okpg33Y1 : pg33Y1.todas
    (Testigo.ver columnas pg33F.carta pg33T.inicio sinGiros) := by decide +kernel

private noncomputable def pg33Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-33-2.ped"
private theorem okpg33Y2 : pg33Y2.todas
    (Testigo.ver columnas pg33F.carta pg33T.inicio sinGiros) := by decide +kernel

private noncomputable def pg33Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-33-3.ped"
private theorem okpg33Y3 : pg33Y3.todas
    (Testigo.ver columnas pg33F.carta pg33T.inicio sinGiros) := by decide +kernel

private noncomputable def pg33Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-33-4.ped"
private theorem okpg33Y4 : pg33Y4.todas
    (Testigo.ver columnas pg33F.carta pg33T.inicio sinGiros) := by decide +kernel

noncomputable def pg33Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg33Y0) (bancoP pg33Y1)) (Coleccion.rama (bancoP pg33Y2) (Coleccion.rama (bancoP pg33Y3) (bancoP pg33Y4))))

theorem pg33Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg33M A 33) :
    Acredita (Excepcion A columnas) pg33Banco := by
  have a := listapg33F.menu reglaspg33G (M:=A) h
  have u := prodpg33T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg33Y0) (aceptaP z a u (no_gira _) okpg33Y1)) (acreditar (aceptaP z a u (no_gira _) okpg33Y2) (acreditar (aceptaP z a u (no_gira _) okpg33Y3) (aceptaP z a u (no_gira _) okpg33Y4))))

#print axioms pg33Verificado

end Particion592.Nucleo.Caso5
