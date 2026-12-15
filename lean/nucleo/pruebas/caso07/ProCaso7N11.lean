import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg11extra : Nat := tomaNumero% "datos/P7-11.extra"
noncomputable def pg11M : Mundo := presenta baseL 11 pg11extra

private noncomputable def pg11G : Grupo := tomaGrupo% "datos/P7-11.serie"
private theorem pg11Gf0 : pg11G.t.bien pg11M.n pg11M.w := by decide +kernel
private theorem pg11Gf1 : buscar pg11M pg11G.b pg11G.mascara pg11G.t.a pg11G.d.a pg11G.a := by decide +kernel
private theorem pg11Gf2 : buscar pg11M pg11G.b pg11G.mascara pg11G.t.b pg11G.d.b pg11G.l := by decide +kernel
private theorem pg11Gf3 : buscar pg11M pg11G.b pg11G.mascara pg11G.t.c pg11G.d.c pg11G.c := by decide +kernel
private theorem pg11Gf4 : enlaza pg11M pg11G.t pg11G.d 1 pg11G.u := by decide +kernel
private theorem pg11Gf5 : enlaza pg11M pg11G.t pg11G.d 2 pg11G.v := by decide +kernel
private theorem pg11Gf6 : enlaza pg11M pg11G.t pg11G.d 3 pg11G.w := by decide +kernel
private theorem reglaspg11G : Reglas pg11M pg11G :=
  ⟨pg11Gf0,pg11Gf1,pg11Gf2,pg11Gf3,pg11Gf4,pg11Gf5,pg11Gf6⟩

private noncomputable def pg11F : Placa := tomaPlaca% "datos/P7-11.placa"
private theorem pg11Ff0 : pg11F.normal := by decide +kernel
private theorem pg11Ff1 : sinLetras pg11F.n pg11F.nodos := by decide +kernel
private theorem pg11Ff2 : pg11F.giros := by decide +kernel
private theorem pg11Ff3 : seguidas pg11F.m pg11F.nodos pg11F.cola pg11F.reforzar := by decide +kernel
private theorem pg11Ff4 : presenteEn pg11F.n pg11F.nodos pg11F.pago pg11F.acierto := by decide +kernel
private theorem pg11Ff5 : presenteEn pg11F.n pg11F.nodos pg11F.falta pg11F.fallo := by decide +kernel
private theorem pg11Ff6 : buscar pg11M pg11G.b pg11G.mascara pg11F.idiomas pg11F.destinos pg11F.busqueda := by decide +kernel
private theorem pg11Ff7 : saltos pg11M pg11F.n pg11F.nodos pg11F.falta pg11F.idiomas pg11F.destinos := by decide +kernel
private theorem pg11Ff8 : bordes pg11M.n pg11F.n pg11G.t pg11F.nodos pg11F.pago pg11F.cola := by decide +kernel
private theorem pg11Ff9 : pg11F.publica := by decide +kernel
private theorem listapg11F : Lista pg11M pg11G pg11F :=
  ⟨pg11Ff0,pg11Ff1,pg11Ff2,pg11Ff3,pg11Ff4,pg11Ff5,pg11Ff6,pg11Ff7,pg11Ff8,pg11Ff9⟩

private noncomputable def pg11T : TablaProducto := tomaProducto% "datos/P7-11.prod"
private theorem pg11Tf0 : pg11M.w=28 := by decide +kernel
private theorem pg11Tf1 : acaba pg11M.n pg11T.t := by decide +kernel
private theorem pg11Tf2 : registro pg11M.m pg11T.inicio.cant pg11T.t pg11T.inicio.datos := by decide +kernel
private theorem pg11Tf3 : indica pg11M.m pg11T.lista pg11T.inicio.control := by decide +kernel
private theorem pg11Tf4 : carga pg11M.m pg11T.lista pg11T.t pg11T.v pg11T.completar := by decide +kernel
private theorem pg11Tf5 : buscar pg11M pg11T.b pg11T.mascara pg11T.t.a pg11T.d.x pg11T.da := by decide +kernel
private theorem pg11Tf6 : buscar pg11M pg11T.b pg11T.mascara pg11T.t.b pg11T.d.y pg11T.db := by decide +kernel
private theorem pg11Tf7 : enLetra pg11M pg11T.t pg11T.d 1 pg11T.uno := by decide +kernel
private theorem pg11Tf8 : enLetra pg11M pg11T.t pg11T.d 2 pg11T.dos := by decide +kernel
private theorem pg11Tf9 : enLetra pg11M pg11T.t pg11T.d 3 pg11T.tres := by decide +kernel
private theorem pg11Tf10 : porTres pg11M pg11T.t pg11T.v pg11T.d pg11T.separador := by decide +kernel
private theorem prodpg11T : Probada pg11M pg11T :=
  ⟨pg11Tf0,pg11Tf1,pg11Tf2,pg11Tf3,pg11Tf4,pg11Tf5,pg11Tf6,pg11Tf7,pg11Tf8,pg11Tf9,pg11Tf10⟩

private noncomputable def pg11Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-11-0.ped"
private theorem okpg11Y0 : pg11Y0.todas
    (Testigo.ver columnas pg11F.carta pg11T.inicio sinGiros) := by decide +kernel

private noncomputable def pg11Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-11-1.ped"
private theorem okpg11Y1 : pg11Y1.todas
    (Testigo.ver columnas pg11F.carta pg11T.inicio sinGiros) := by decide +kernel

private noncomputable def pg11Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-11-2.ped"
private theorem okpg11Y2 : pg11Y2.todas
    (Testigo.ver columnas pg11F.carta pg11T.inicio sinGiros) := by decide +kernel

private noncomputable def pg11Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-11-3.ped"
private theorem okpg11Y3 : pg11Y3.todas
    (Testigo.ver columnas pg11F.carta pg11T.inicio sinGiros) := by decide +kernel

private noncomputable def pg11Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-11-4.ped"
private theorem okpg11Y4 : pg11Y4.todas
    (Testigo.ver columnas pg11F.carta pg11T.inicio sinGiros) := by decide +kernel

noncomputable def pg11Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg11Y0) (bancoP pg11Y1)) (Coleccion.rama (bancoP pg11Y2) (Coleccion.rama (bancoP pg11Y3) (bancoP pg11Y4))))

theorem pg11Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg11M A 11) :
    Acredita (Excepcion A columnas) pg11Banco := by
  have a := listapg11F.menu reglaspg11G (M:=A) h
  have u := prodpg11T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg11Y0) (aceptaP z a u (no_gira _) okpg11Y1)) (acreditar (aceptaP z a u (no_gira _) okpg11Y2) (acreditar (aceptaP z a u (no_gira _) okpg11Y3) (aceptaP z a u (no_gira _) okpg11Y4))))

#print axioms pg11Verificado

end Particion592.Nucleo.Caso7
