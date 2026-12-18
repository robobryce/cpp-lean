/-
`CppStd.Containers.Part10`: unit containers-10 of the C++ working draft
(`containers.tex`, lines 20514-22933): contiguous access (`std::span`,
[views.contiguous], [span.syn], [views.span]) and multidimensional access
(`std::extents`, the layout mapping requirements and the `layout_left` and
`layout_right` policies, [views.multidim], [mdspan.overview], [mdspan.syn],
[mdspan.extents], [mdspan.layout]).

Modules:
- `Containers.Part10.Basic`: shared vocabulary (extent arithmetic, index types,
  the index space, the memory model, the language oracle).
- `Containers.Part10.Span`: `std::span` ([span.cons], [span.deduct], [span.sub],
  [span.obs], [span.elem], [span.iterators], [span.objectrep]).
- `Containers.Part10.Extents`: `std::extents` ([mdspan.extents.overview],
  [mdspan.extents.expo], [mdspan.extents.cons], [mdspan.extents.obs],
  [mdspan.extents.cmp]).
- `Containers.Part10.LayoutGeneral`: layout mapping requirements and mixed-radix
  arithmetic ([mdspan.layout.general], [mdspan.layout.reqmts],
  [mdspan.layout.policy.reqmts], [mdspan.layout.policy.overview]).
- `Containers.Part10.LayoutLeftRight`: `layout_left::mapping` and
  `layout_right::mapping` ([mdspan.layout.left], [mdspan.layout.right]).
- `Containers.Part10.Mdspan`: `dextents`, `dims` and the policy requirement proofs.
- `Containers.Part10.SpanCons`: the `constexpr`/`noexcept`/`explicit` properties of the
  span constructors ([span.cons]).
- `Containers.Part10.SpanIter`: a concrete `span::iterator` ([span.iterators]).
- `Containers.Part10.LayoutReqmts`: copy/move/swap/equality operations, the
  `< numeric_limits<index_type>::max()` bound and the affine form of strided
  mappings ([mdspan.layout.reqmts]).
- `Containers.Part10.LayoutCons`: the `layout_stride` and padded-mapping constructors of
  `layout_left::mapping` and `layout_right::mapping` ([mdspan.layout.left.cons],
  [mdspan.layout.right.cons]).
-/
import CppStd.Containers.Part10.Basic
import CppStd.Containers.Part10.Span
import CppStd.Containers.Part10.Extents
import CppStd.Containers.Part10.LayoutGeneral
import CppStd.Containers.Part10.LayoutLeftRight
import CppStd.Containers.Part10.Mdspan
import CppStd.Containers.Part10.SpanCons
import CppStd.Containers.Part10.SpanIter
import CppStd.Containers.Part10.LayoutReqmts
import CppStd.Containers.Part10.LayoutCons
