struct Quad { float2 at; float2 size; float4 from; float4 fill; float4 edge_color; float round_; float edge; float soft; float kind; };
struct Out { float4 at : SV_Position; float2 inside : A; float2 where : B; nointerpolation uint i : C; };
StructuredBuffer<Quad> all_ : register(t0);
StructuredBuffer<float2> screen : register(t1);
Texture2D<float4> letters : register(t8);
Texture2D<float4> pictures : register(t9);
SamplerState smooth_ : register(s1);
Out corner(uint v : SV_VertexID, uint i : SV_InstanceID) {
    Quad q = all_[i];
    float2 unit = float2(v & 1, v >> 1);
    float grow = q.kind == 0 ? 1 + q.soft : 0;
    float2 size = q.size + 2 * grow;
    float2 at = q.at - grow + unit * size;
    Out o;
    o.at = float4(at.x / screen[0].x * 2 - 1, 1 - at.y / screen[0].y * 2, 0, 1);
    o.inside = unit * size - size / 2;
    o.where = q.from.xy + unit * q.from.zw;
    o.i = i;
    return o;
}
float4 paint(Out o) : SV_Target {
    Quad q = all_[o.i];
    if (q.kind == 1) return q.fill * letters.Load(int3(o.where, 0)).r;
    if (q.kind == 2) {
        float w, h;
        pictures.GetDimensions(w, h);
        return pictures.SampleLevel(smooth_, o.where / float2(w, h), 0) * q.fill.a;
    }
    float2 half_size = q.size / 2;
    float round_ = min(q.round_, min(half_size.x, half_size.y));
    float2 d = abs(o.inside) - half_size + round_;
    float away = length(max(d, 0)) + min(max(d.x, d.y), 0) - round_;
    if (q.soft > 0) return q.fill * (1 - smoothstep(-q.soft, q.soft, away));
    float cover = saturate(0.5 - away);
    float inner = q.edge > 0 ? saturate(0.5 - away - q.edge) : 1;
    return lerp(q.edge_color, q.fill, inner) * cover;
}
